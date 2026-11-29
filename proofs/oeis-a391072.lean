import OMAStatements.S_oeis_a391072

namespace SieveGrowth
open OMA.S_oeis_a391072

lemma lower (n : ℕ) (hn : 3 ≤ n) : n ≤ a n := by
  have hp : n ≤ Nat.nth Nat.Prime (n - 1) := by
    have h := Nat.add_two_le_nth_prime (n - 1)
    omega
  have hprod : 1 ≤ ∏ i ∈ Finset.Icc 2 (n - 1),
      (Nat.nth Nat.Prime (i - 1) - 2) := by
    apply Finset.one_le_prod
    intro i hi
    have hi2 := (Finset.mem_Icc.mp hi).1
    have h := Nat.add_two_le_nth_prime (i - 1)
    omega
  simp only [a, if_neg (by omega : ¬ n ≤ 1), if_neg (by omega : n ≠ 2)]
  exact hp.trans (Nat.le_mul_of_pos_right _ hprod)

end SieveGrowth

theorem OMA.solution : type_of% @OMA.S_oeis_a391072.main := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro b
  refine ⟨max b 3, ?_⟩
  intro n hn
  exact (le_max_left b 3).trans (hn.trans (SieveGrowth.lower n ((le_max_right b 3).trans hn)))

