import OMAStatements.S_oeis_a088195

/-!
A certified counterexample to the first implication in Adorjan's A088195
conjecture. Consecutive primes q=574003 and p=574031 have largest
quadratic residues 574001 and 574000. Thus D=-1 but M=31, not 7.
Primality and the composite gap are certified by norm_num. Explicit
square roots and certified Legendre symbols establish both maxima.
Credit: @rgoldman73-dev (Codex).
-/

open OMA.S_oeis_a088195

namespace A088195Disproof

lemma largest_eq {p a : ℕ} (ha : a < p) (hs : IsSquare (a : ZMod p))
    (hb : ∀ b : ℕ, a < b → b < p → ¬ IsSquare (b : ZMod p)) :
    largestResidue p = a := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro b h
    obtain ⟨hr, hs⟩ := Finset.mem_filter.1 h
    have hr := Finset.mem_range.1 hr
    by_contra hle
    exact hb b (by simpa using hle) hr hs
  · exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 ha, hs⟩)

lemma q_prime : Nat.Prime 574003 := by norm_num
lemma p_prime : Nat.Prime 574031 := by norm_num

lemma q_value : largestResidue 574003 = 574001 := by
  have hs : IsSquare (574001 : ZMod 574003) := ⟨370481, by decide⟩
  haveI : Fact (Nat.Prime 574003) := ⟨q_prime⟩
  apply largest_eq (p := 574003) (a := 574001) (by norm_num) hs
  intro b hb hbp
  apply (legendreSym.eq_neg_one_iff' 574003).mp
  interval_cases b <;> norm_num

lemma p_value : largestResidue 574031 = 574000 := by
  have hs : IsSquare (574000 : ZMod 574031) := ⟨291852, by decide⟩
  haveI : Fact (Nat.Prime 574031) := ⟨p_prime⟩
  apply largest_eq (p := 574031) (a := 574000) (by norm_num) hs
  intro b hb hbp
  apply (legendreSym.eq_neg_one_iff' 574031).mp
  interval_cases b <;> norm_num

lemma consecutive : ∀ r : ℕ, 574003 < r → r < 574031 → ¬ r.Prime := by
  intro r hr hrp
  interval_cases r <;> norm_num

end A088195Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088195.main) := by
  intro h
  have hc := h 574003 574031 A088195Disproof.q_prime A088195Disproof.p_prime
    (by norm_num) A088195Disproof.consecutive
  rw [A088195Disproof.q_value, A088195Disproof.p_value] at hc
  norm_num at hc
