import Fibonacci987.Prefix
import Fibonacci987.Suffix
import Fibonacci987.Block

namespace OMA.S_oeis_a273003

theorem main : IsGreatest {x : ℕ | ∃ n : ℕ, Nat.fib n = x ∧ IsDescendingDigits x} 987 :=
  OMA.R_oeis_a273003_R1.main OMA.member987
    (OMA.R_oeis_a273003_R1_H2_R1.main Fib987.blockGrowth OMA.prefixVerified OMA.suffixVerified)

#check OMA.S_oeis_a273003.main
#print axioms Matveev.matveev_real
#print axioms Fib987.blockGrowth
#print axioms OMA.prefixVerified
#print axioms OMA.suffixVerified
#print axioms OMA.S_oeis_a273003.main

end OMA.S_oeis_a273003
