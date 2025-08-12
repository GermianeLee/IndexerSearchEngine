import sys
import os
import re
import math
import sqlite3
import time

# Define stop words (50 common words)
STOP_WORDS = {
    'a', 'an', 'and', 'are', 'as', 'at', 'be', 'by', 'for', 'from', 'has', 'he',
    'in', 'is', 'it', 'its', 'of', 'on', 'that', 'the', 'to', 'was', 'were', 'will',
    'with', 'i', 'you', 'we', 'they', 'this', 'but', 'or', 'not', 'all', 'any', 'both',
    'each', 'few', 'more', 'most', 'other', 'some', 'such', 'no', 'nor', 'only', 'own',
    'same', 'so', 'than', 'too', 'very'
}

# Global counters
documents = 0
tokens = 0
terms = 0
stop_words_count = 0

# Database dictionary for in-memory processing
database = {}
term_block_size = 50000  # Approximate term limit per block
current_block_terms = 0  # Counter for terms in the current block

# Regular expressions
chars = re.compile(r'\W+')  # Split on non-word characters
pattid = re.compile(r'(\d{3})/(\d{3})/(\d{3})')  # Extract ID from path
punct_start = re.compile(r'^\W')  # Terms starting with punctuation
number_term = re.compile(r'^\d+$')  # Terms that are numbers


# Term class to store term information
class Term:
    def __init__(self):
        self.termid = 0
        self.termfreq = 0
        self.docs = 0
        self.docids = {}


# Porter Stemmer class (integrated from porterstemmer.py.txt)
class PorterStemmer:
    def __init__(self):
        self.b = ""
        self.k = 0
        self.k0 = 0
        self.j = 0

    def cons(self, i):
        if self.b[i] in 'aeiou':
            return 0
        if self.b[i] == 'y':
            if i == self.k0:
                return 1
            else:
                return not self.cons(i - 1)
        return 1

    def m(self):
        n = 0
        i = self.k0
        while True:
            if i > self.j:
                return n
            if not self.cons(i):
                break
            i += 1
        i += 1
        while True:
            while True:
                if i > self.j:
                    return n
                if self.cons(i):
                    break
                i += 1
            i += 1
            n += 1
            while True:
                if i > self.j:
                    return n
                if not self.cons(i):
                    break
                i += 1
            i += 1

    def vowelinstem(self):
        for i in range(self.k0, self.j + 1):
            if not self.cons(i):
                return 1
        return 0

    def doublec(self, j):
        if j < (self.k0 + 1):
            return 0
        if self.b[j] != self.b[j - 1]:
            return 0
        return self.cons(j)

    def cvc(self, i):
        if i < (self.k0 + 2) or not self.cons(i) or self.cons(i - 1) or not self.cons(i - 2):
            return 0
        ch = self.b[i]
        if ch in 'wxy':
            return 0
        return 1

    def ends(self, s):
        length = len(s)
        if s[-1] != self.b[self.k]:
            return 0
        if length > (self.k - self.k0 + 1):
            return 0
        if self.b[self.k - length + 1:self.k + 1] != s:
            return 0
        self.j = self.k - length
        return 1

    def setto(self, s):
        length = len(s)
        self.b = self.b[:self.j + 1] + s + self.b[self.j + length + 1:]
        self.k = self.j + length

    def r(self, s):
        if self.m() > 0:
            self.setto(s)

    def step1ab(self):
        if self.b[self.k] == 's':
            if self.ends("sses"):
                self.k -= 2
            elif self.ends("ies"):
                self.setto("i")
            elif self.b[self.k - 1] != 's':
                self.k -= 1
        if self.ends("eed"):
            if self.m() > 0:
                self.k -= 1
        elif (self.ends("ed") or self.ends("ing")) and self.vowelinstem():
            self.k = self.j
            if self.ends("at"):
                self.setto("ate")
            elif self.ends("bl"):
                self.setto("ble")
            elif self.ends("iz"):
                self.setto("ize")
            elif self.doublec(self.k):
                self.k -= 1
                ch = self.b[self.k]
                if ch in 'lsz':
                    self.k += 1
            elif self.m() == 1 and self.cvc(self.k):
                self.setto("e")

    def step1c(self):
        if self.ends("y") and self.vowelinstem():
            self.b = self.b[:self.k] + 'i' + self.b[self.k + 1:]

    def step2(self):
        if self.b[self.k - 1] == 'a':
            if self.ends("ational"):
                self.r("ate")
            elif self.ends("tional"):
                self.r("tion")
        elif self.b[self.k - 1] == 'c':
            if self.ends("enci"):
                self.r("ence")
            elif self.ends("anci"):
                self.r("ance")
        elif self.b[self.k - 1] == 'e':
            if self.ends("izer"): self.r("ize")
        elif self.b[self.k - 1] == 'l':
            if self.ends("bli"):
                self.r("ble")
            elif self.ends("alli"):
                self.r("al")
            elif self.ends("entli"):
                self.r("ent")
            elif self.ends("eli"):
                self.r("e")
            elif self.ends("ousli"):
                self.r("ous")
        elif self.b[self.k - 1] == 'o':
            if self.ends("ization"):
                self.r("ize")
            elif self.ends("ation"):
                self.r("ate")
            elif self.ends("ator"):
                self.r("ate")
        elif self.b[self.k - 1] == 's':
            if self.ends("alism"):
                self.r("al")
            elif self.ends("iveness"):
                self.r("ive")
            elif self.ends("fulness"):
                self.r("ful")
            elif self.ends("ousness"):
                self.r("ous")
        elif self.b[self.k - 1] == 't':
            if self.ends("aliti"):
                self.r("al")
            elif self.ends("iviti"):
                self.r("ive")
            elif self.ends("biliti"):
                self.r("ble")
        elif self.b[self.k - 1] == 'g':
            if self.ends("logi"): self.r("log")

    def step3(self):
        if self.b[self.k] == 'e':
            if self.ends("icate"):
                self.r("ic")
            elif self.ends("ative"):
                self.r("")
            elif self.ends("alize"):
                self.r("al")
        elif self.b[self.k] == 'i':
            if self.ends("iciti"): self.r("ic")
        elif self.b[self.k] == 'l':
            if self.ends("ical"):
                self.r("ic")
            elif self.ends("ful"):
                self.r("")
        elif self.b[self.k] == 's':
            if self.ends("ness"): self.r("")

    def step4(self):
        if self.b[self.k - 1] == 'a':
            if self.ends("al"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'c':
            if self.ends("ance"):
                pass
            elif self.ends("ence"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'e':
            if self.ends("er"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'i':
            if self.ends("ic"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'l':
            if self.ends("able"):
                pass
            elif self.ends("ible"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'n':
            if self.ends("ant"):
                pass
            elif self.ends("ement"):
                pass
            elif self.ends("ment"):
                pass
            elif self.ends("ent"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'o':
            if self.ends("ion") and self.b[self.j] in 'st':
                pass
            elif self.ends("ou"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 's':
            if self.ends("ism"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 't':
            if self.ends("ate"):
                pass
            elif self.ends("iti"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'u':
            if self.ends("ous"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'v':
            if self.ends("ive"):
                pass
            else:
                return
        elif self.b[self.k - 1] == 'z':
            if self.ends("ize"):
                pass
            else:
                return
        else:
            return
        if self.m() > 1:
            self.k = self.j

    def step5(self):
        self.j = self.k
        if self.b[self.k] == 'e':
            a = self.m()
            if a > 1 or (a == 1 and not self.cvc(self.k - 1)):
                self.k -= 1
        if self.b[self.k] == 'l' and self.doublec(self.k) and self.m() > 1:
            self.k -= 1

    def stem(self, p, i, j):
        self.b = p
        self.k = j
        self.k0 = i
        if self.k <= self.k0 + 1:
            return self.b
        self.step1ab()
        self.step1c()
        self.step2()
        self.step3()
        self.step4()
        self.step5()
        return self.b[self.k0:self.k + 1]


# Initialize Porter Stemmer
stemmer = PorterStemmer()


# Split line into tokens
def splitchars(line):
    return chars.split(line)


# Write block to disk
def write_block_to_disk(cur, con):
    global database, current_block_terms
    for term, term_obj in database.items():
        cur.execute("insert into TermDictionary values (?, ?)", (term, term_obj.termid))
        for docid, tf in term_obj.docids.items():
            df = term_obj.docs
            idf = math.log(documents / df) if df > 0 else 0
            tfidf = tf * idf
            cur.execute("insert into Posting values (?, ?, ?, ?, ?)",
                        (term_obj.termid, docid, tfidf, df, tf))
    con.commit()
    database.clear()
    current_block_terms = 0  # Reset only the block counter


# Process tokens from a line
def parsetoken(line, cur, con):
    global documents, tokens, terms, stop_words_count, current_block_terms
    line = line.replace('\t', ' ').strip()
    l = splitchars(line)
    for elmt in l:
        elmt = elmt.replace('\n', '').lower().strip()
        if not elmt:
            continue
        tokens += 1

        # Skip stop words
        if elmt in STOP_WORDS:
            stop_words_count += 1
            continue

        # Skip terms starting with punctuation, numbers, or length <= 2
        if (punct_start.match(elmt) or
                number_term.match(elmt) or
                len(elmt) <= 2):
            continue

        # Apply Porter Stemming
        stemmed = stemmer.stem(elmt, 0, len(elmt) - 1)
        if not stemmed:
            continue

        # Add term to database
        if stemmed not in database:
            terms += 1
            current_block_terms += 1
            database[stemmed] = Term()
            database[stemmed].termid = terms
            database[stemmed].docids = {}
            database[stemmed].docs = 0

        if documents not in database[stemmed].docids:
            database[stemmed].docs += 1
            database[stemmed].docids[documents] = 0

        database[stemmed].docids[documents] += 1

        # Write to disk if term block size exceeded
        if current_block_terms >= term_block_size:
            write_block_to_disk(cur, con)

    return l


# Process a single file
def process(filename, cur, con):
    try:
        with open(filename, 'r', encoding='utf-8') as file:
            for l in file:
                parsetoken(l, cur, con)
    except IOError:
        print(f"Error in file {filename}")
        return False
    return True


# Recursively walk directory and process files
def walkdir(cur, con, dirname):
    global documents
    try:
        all_items = os.listdir(dirname)
    except OSError:
        print(f"Error accessing directory {dirname}")
        return
    for f in all_items:
        path = os.path.join(dirname, f)
        if os.path.isdir(path):
            walkdir(cur, con, path)
        else:
            documents += 1
            cur.execute("insert into DocumentDictionary values (?, ?)", (path, documents))
            process(path, cur, con)


def main():
    global documents
    t2 = time.localtime()
    print('Start Time: %.2d:%.2d' % (t2.tm_hour, t2.tm_min))

    folder = r"C:\Users\GongLee73\PycharmProjects\PythonProjectCS3308Unit4\cacm"
    db_path = r"C:\Users\GongLee73\PycharmProjects\PythonProjectCS3308Unit4\indexer_part2.db"

    # Ensure the directory for the database exists
    db_dir = os.path.dirname(db_path)
    if not os.path.exists(db_dir):
        try:
            os.makedirs(db_dir)
            print(f"Created directory: {db_dir}")
        except OSError as e:
            print(f"Failed to create directory {db_dir}: {e}")
            sys.exit(1)

    # Connect to the database
    try:
        con = sqlite3.connect(db_path)
        con.isolation_level = None
    except sqlite3.OperationalError as e:
        print(f"Failed to connect to database at {db_path}: {e}")
        sys.exit(1)

    cur = con.cursor()

    # Create database tables
    cur.execute("drop table if exists DocumentDictionary")
    cur.execute("drop index if exists idxDocumentDictionary")
    cur.execute("create table if not exists DocumentDictionary (DocumentName text, DocId int)")
    cur.execute("create index if not exists idxDocumentDictionary on DocumentDictionary (DocId)")

    cur.execute("drop table if exists TermDictionary")
    cur.execute("drop index if exists idxTermDictionary")
    cur.execute("create table if not exists TermDictionary (Term text, TermId int)")
    cur.execute("create index if not exists idxTermDictionary on TermDictionary (TermId)")

    cur.execute("drop table if exists Posting")
    cur.execute("drop index if exists idxPosting1")
    cur.execute("drop index if exists idxPosting2")
    cur.execute("create table if not exists Posting (TermId int, DocId int, tfidf real, docfreq int, termfreq int)")
    cur.execute("create index if not exists idxPosting1 on Posting (TermId)")
    cur.execute("create index if not exists idxPosting2 on Posting (DocId)")

    # Process corpus
    walkdir(cur, con, folder)

    # Write any remaining terms to disk
    if database:
        write_block_to_disk(cur, con)

    t2 = time.localtime()
    print('Indexing Complete, write to disk: %.2d:%.2d' % (t2.tm_hour, t2.tm_min))

    # Print statistics
    print(f"Documents {documents}")
    print(f"Terms {terms}")
    print(f"Tokens {tokens}")
    print(f"Token: {elmt}, Total tokens: {tokens}")
    print(f"Stop Words {stop_words_count}")

    con.commit()
    con.close()

    t2 = time.localtime()
    print('End Time: %.2d:%.2d' % (t2.tm_hour, t2.tm_min))


if __name__ == '__main__':
    main()
