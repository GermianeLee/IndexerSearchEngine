This Python program generates and displays a truth table for a logical knowledge base involving three propositions: P, Q, and R.
It defines logical operations for conjunction (P ∧ Q) and implication ((P ∧ Q) → R, Q → P) and evaluates a knowledge base expression 
KB = ((P ∧ Q) → R) ∧ (Q → P) ∧ Q. The program then checks whether KB implies R (KB → R). The KnowledgeBase class computes intermediate
truth values for these propositions and stores them in a list. The print_truth_table function formats and prints the results as a neatly
aligned Markdown-style table. In main(), all possible truth value combinations of P, Q, and R are generated,
evaluated using the knowledge base logic, and printed. This allows users to see how the knowledge base behaves under every possible set of truth assignments.
