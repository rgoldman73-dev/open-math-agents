import OMAStatements.S_oeis_a277930
import Mathlib

/-!
Proof of Schulte's August 2017 A277930 conjecture.
Sources: https://oeis.org/A277930, https://oeis.org/A234950,
and https://oeis.org/A009766.

The statement uses the source's established Catalan-sum formula for the
even coefficients and the defining binomial transform for Borel's triangle.
The classical Catalan-triangle recurrence and Borel binomial transform
are also described by Cai and Yan, arXiv:1804.01597, Section 2, and Barry,
arXiv:2001.08799. These standard ingredients are proved here from the
binomial definitions. Their weighted row identity then telescopes to the
conjectured formula. No unproved identity or generating-function square
root is used as a hypothesis.
-/

open Finset

namespace A277930Proof

open OMA.S_oeis_a277930

def Q (n : ℕ) (t : ℤ) : ℤ := ∑ s ∈ range (n+1), C n s * t^s

lemma C_zero (n : ℕ) : C n 0 = 1 := by simp [C]

lemma C_pascal (n s : ℕ) : C (n+1) (s+1) = C (n+1) s + C n (s+1) := by
  have h₁ : (Nat.choose (n+s+2) (n+1) : ℤ) =
      Nat.choose (n+s+1) n + Nat.choose (n+s+1) (n+1) := by
    exact_mod_cast Nat.choose_succ_succ' (n+s+1) n
  have h₂ : (Nat.choose (n+s+2) (n+2) : ℤ) =
      Nat.choose (n+s+1) (n+1) + Nat.choose (n+s+1) (n+2) := by
    exact_mod_cast Nat.choose_succ_succ' (n+s+1) (n+1)
  simp only [C]
  rw [show n+1+(s+1) = n+s+2 by omega, show n+1+s = n+s+1 by omega,
    show n+(s+1) = n+s+1 by omega]
  linear_combination h₁ - h₂

lemma C_above (n : ℕ) : C n (n+1) = 0 := by
  simp only [C, show n+(n+1) = 2*n+1 by omega, Nat.choose_symm_half, sub_self]

lemma C_diag (n : ℕ) : C n n = catalan n := by
  have h : ((n : ℤ)+1)*(catalan n : ℤ) = Nat.choose (2*n) n := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h' : (Nat.choose (2*n) (n+1) : ℤ)*((n : ℤ)+1) =
      (Nat.choose (2*n) n : ℤ)*n := by
    exact_mod_cast (by simpa [show 2*n-n=n by omega] using Nat.choose_succ_right_eq (2*n) n)
  unfold C
  rw [show n+n=2*n by omega]
  nlinarith

lemma weighted (n m : ℕ) (t : ℤ) :
    (∑ s ∈ range (m+1), C n s*t^s) +
      (t-1)*(∑ s ∈ range (m+1), C (n+1) s*t^s) = C (n+1) m*t^(m+1) := by
  induction m with
  | zero => simp [C_zero]
  | succ m ih =>
    rw [sum_range_succ (fun s => C n s*t^s) (m+1),
      sum_range_succ (fun s => C (n+1) s*t^s) (m+1), C_pascal,
      pow_succ t (m+1)]
    linear_combination ih

lemma Q_step (n : ℕ) (t : ℤ) :
    Q n t + (t-1)*Q (n+1) t = (catalan (n+1) : ℤ)*t^(n+2) := by
  have h := weighted n (n+1) t
  rw [sum_range_succ (fun s => C n s*t^s), C_above, zero_mul, add_zero,
    C_diag] at h
  exact h

lemma binomial_eval (m N : ℕ) (h : m ≤ N) (k : ℤ) :
    (∑ i ∈ range (N+1), (Nat.choose m i : ℤ)*k^i) = (k+1)^m := by
  have he : (∑ i ∈ range (m+1), (Nat.choose m i : ℤ)*k^i) = (k+1)^m := by
    simpa [mul_comm] using (add_pow k 1 m).symm
  rw [← he]
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi hn
  have hm : m < i := by simp only [mem_range] at hn; omega
  simp [Nat.choose_eq_zero_of_lt hm]

lemma B_eval (n : ℕ) (k : ℤ) :
    (∑ i ∈ range (n+1), B n i*k^i) = Q n (k+1) := by
  simp only [B, Q, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  simp_rw [show ∀ i, (Nat.choose s i : ℤ)*C n s*k^i = C n s*((Nat.choose s i : ℤ)*k^i) by intro i; ring]
  rw [← mul_sum, binomial_eval s n (by simp only [mem_range] at hs; omega)]

lemma a_formula (k n : ℕ) :
    evenCoeff k n = 1+2*(k : ℤ)+2*(-(k : ℤ))^(n+2)*Q n (k+1) := by
  induction n with
  | zero => simp [evenCoeff, Q, C_zero]; ring
  | succ n ih =>
    have h := Q_step n ((k : ℤ)+1)
    simp only [add_sub_cancel_right] at h
    have hp := congrArg (fun z : ℤ => (-(k : ℤ))^(n+2)*z) h
    have ha : evenCoeff k (n+1) = evenCoeff k n - 2*(catalan (n+1) : ℤ)*(-(k : ℤ)*(k+1))^(n+2) := by
      simp only [evenCoeff, sum_range_succ]
      ring
    rw [ha, ih, mul_pow, pow_succ (-(k : ℤ)) (n+2)]
    linear_combination 2*hp

theorem identity (k n : ℕ) :
    evenCoeff k n = 1+2*(k : ℤ)+2*(-(k : ℤ))^(n+2)*
      (∑ i ∈ range (n+1), B n i*(k : ℤ)^i) := by
  rw [B_eval, a_formula]

end A277930Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a277930.main :=
  A277930Proof.identity
