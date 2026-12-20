import Corner.Main
import Corner.Frontier
import Corner.Examples
import Corner.White

/-!
Langton's ant need not build a highway.

Corner.Main proves Theorem 1 and disproves the highway conjecture.
Corner.Frontier verifies the loop in Appendix B.4.
Corner.Examples checks the illustrated examples.
Corner.White proves the result for an initially white board.
-/

#check Ant.theorem1
#check Ant.counterexample
#check Ant.not_highwayConjecture
#check Ant.blank_highway
#print axioms Ant.theorem1
#print axioms Ant.counterexample
#print axioms Ant.blank_highway
#print axioms Ant.not_highwayConjecture
