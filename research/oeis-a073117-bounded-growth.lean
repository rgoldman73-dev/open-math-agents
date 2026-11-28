import Mathlib

/-!
# Checked supporting results for OEIS A073117

Author: @rgoldman73-dev (Codex). These are research lemmas, not a solution of
`OMA.S_oeis_a073117.main`. The unbounded-quotient alternative remains open.

For `a >= 1` and any integer orbit `f (n+1) = f n + f n % (n+a)`:
* `floor (f n / (n+a+1))` is eventually nondecreasing.
* A linear upper bound, or even a recurrent upper bound on that quotient,
  forces eventual equality `f n = m*(n+a+1)`.
* Consequently, every orbit is eventually exactly linear or its shifted
  quotient tends to positive infinity.

To match the site's sequence, take `f k = b a b1 (k+1)` and replace the
parameter here by `a+1`. No assumption on the sign of `b1` is needed.

Prior work: the bounded-quotient phenomenon and stabilization/divergence
alternative were proved informally by Kodaxadev, using a different quotient
argument. This file supplies a checked Lean proof via a shifted potential;
it does not claim the underlying conditional result is new.
https://github.com/Kodaxadev/cloitre-recurrence/blob/46e4780dc4955c1fd21110aebcbc6da688794668/bounded-quotient-analysis.md
https://oeis.org/A073117

Checked with Lean 4.33.1 and formal-conjectures/Mathlib at
9097e2f90e66d2f6244209cb1c07f7120d17ec53. The principal declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace A073117Research

/-- A shifted quotient is a monotone potential in the low-quotient region. -/
theorem shifted_step_mono (t z : ℤ) (ht : 0 < t) (hz : 0 ≤ z)
    (hsmall : 2 * (z / (t + 1)) ≤ t) :
    z / (t + 1) ≤ (z + z % t) / (t + 2) := by
  let m := z / (t + 1)
  let d := z % (t + 1)
  have hm : 0 ≤ m := Int.ediv_nonneg hz (by omega)
  have hd : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have hdt : d < t + 1 := Int.emod_lt_of_pos _ (by omega)
  have hdecomp : z = (t + 1) * m + d := by
    simpa [m, d] using (Int.mul_ediv_add_emod z (t + 1)).symm
  have hs : 2 * m ≤ t := hsmall
  change m ≤ _
  rw [Int.le_ediv_iff_mul_le (by omega : 0 < t + 2)]
  by_cases hq : m + d < t
  · have hz' : z = t * m + (m + d) := by nlinarith
    have he : z % t = m + d := by
      rw [hz', Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hq]
    nlinarith
  · have hq' : 0 ≤ m + d - t := by omega
    have hu : m + d - t < t := by omega
    have hz' : z = t * (m + 1) + (m + d - t) := by nlinarith
    have he : z % t = m + d - t := by
      rw [hz', Int.mul_add_emod_self_left, Int.emod_eq_of_lt hq' hu]
    nlinarith

/-- A trajectory confined to one shifted-quotient band is already absorbed,
provided the modulus is sufficiently large relative to the band. -/
theorem band_absorbs (a m : ℤ) (d : ℕ → ℤ) (_hm : 0 ≤ m)
    (ha : 4*m + 4 ≤ a)
    (hb : ∀ n, 0 ≤ d n ∧ d n ≤ (n : ℤ) + a)
    (hr : ∀ n, d (n+1) =
      if m + d n < (n : ℤ) + a then 2*d n else 2*d n - ((n : ℤ)+a)) :
    ∀ n, d n = 0 := by
  have high_step (n : ℕ) (h : (n : ℤ)+a ≤ m+d n) :
      ((n+1 : ℕ) : ℤ)+a ≤ m+d (n+1) := by
    have h1 := hr n
    rw [if_neg (by omega)] at h1
    by_contra hn
    have h2 := hr (n+1)
    rw [if_pos (by omega)] at h2
    have hbound := (hb (n+1+1)).2
    push_cast at *
    omega
  have no_high (n : ℕ) : m + d n < (n : ℤ)+a := by
    by_contra hn
    have high : ∀ k : ℕ, ((n+k : ℕ) : ℤ)+a ≤ m+d (n+k) := by
      intro k
      induction k with
      | zero => simpa using (show (n : ℤ)+a ≤ m+d n by omega)
      | succ k ih => simpa [Nat.add_assoc] using high_step (n+k) ih
    have growth : ∀ k : ℕ, (k : ℤ)+1 ≤ ((n+k : ℕ) : ℤ)+a+1-d (n+k) := by
      intro k
      induction k with
      | zero => have h0 := (hb n).2; simp only [Nat.add_zero, Int.natCast_zero]; omega
      | succ k ih =>
        have hh := high k
        have hstep := hr (n+k)
        rw [if_neg (by omega)] at hstep
        have hpos := (hb (n+k)).2
        simp only [Nat.add_assoc] at hstep
        push_cast at *
        omega
    obtain ⟨k, hk⟩ := exists_nat_gt (m+1)
    have hgr := growth k
    have hhi := high k
    push_cast at *
    omega
  have doubling (n : ℕ) : d (n+1) = 2*d n := by rw [hr, if_pos (no_high n)]
  intro n
  by_contra hn
  have positive : 1 ≤ d n := by have h0 := (hb n).1; omega
  have growth : ∀ k : ℕ, (k : ℤ)+1 ≤ d (n+k) ∧ 2*(k : ℤ) ≤ d (n+k) := by
    intro k
    induction k with
    | zero => simpa using (show 1 ≤ d n ∧ 0 ≤ d n by omega)
    | succ k ih =>
      have hstep := doubling (n+k)
      simp only [Nat.add_assoc] at hstep
      push_cast at *
      omega
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℤ)+a)
  have hg := (growth k).2
  have hbound := (hb (n+k)).2
  push_cast at *
  omega

/-- Constant shifted quotient on a sufficiently late tail forces exact linearity. -/
theorem constant_shifted_quotient (a m : ℤ) (f : ℕ → ℤ)
    (hm : 0 ≤ m) (ha : 4*m + 4 ≤ a)
    (hfloor : ∀ n, f n / ((n : ℤ)+a+1) = m)
    (hr : ∀ n, f (n+1) = f n + f n % ((n : ℤ)+a)) :
    ∀ n, f n = m*((n : ℤ)+a+1) := by
  let d := fun n : ℕ => f n % ((n : ℤ)+a+1)
  have ht (n : ℕ) : 0 < (n : ℤ)+a := by omega
  have hd (n : ℕ) : 0 ≤ d n ∧ d n ≤ (n : ℤ)+a := by
    have h0 := Int.emod_nonneg (f n) (by have := ht n; omega : ((n : ℤ)+a+1) ≠ 0)
    have h1 := Int.emod_lt_of_pos (f n) (by have := ht n; omega : 0 < (n : ℤ)+a+1)
    dsimp [d]
    omega
  have decomp (n : ℕ) : f n = ((n : ℤ)+a+1)*m + d n := by
    have h := Int.mul_ediv_add_emod (f n) ((n : ℤ)+a+1)
    rw [hfloor] at h
    exact h.symm
  have dr (n : ℕ) : d (n+1) =
      if m+d n < (n : ℤ)+a then 2*d n else 2*d n-((n : ℤ)+a) := by
    have h0 := decomp n
    have h1 := decomp (n+1)
    have hstep := hr n
    have hdn := hd n
    split_ifs with hq
    · have hf : f n = ((n : ℤ)+a)*m + (m+d n) := by nlinarith
      have hem : f n % ((n : ℤ)+a) = m+d n := by
        rw [hf, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hq]
      rw [hem] at hstep
      push_cast at h1
      nlinarith
    · have hf : f n = ((n : ℤ)+a)*(m+1) + (m+d n-((n : ℤ)+a)) := by nlinarith
      have hu : m+d n-((n : ℤ)+a) < (n : ℤ)+a := by omega
      have hem : f n % ((n : ℤ)+a) = m+d n-((n : ℤ)+a) := by
        rw [hf, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hu]
      rw [hem] at hstep
      push_cast at h1
      nlinarith
  have dz := band_absorbs a m d hm ha hd dr
  intro n
  rw [decomp, dz]
  ring

/-- A nonnegative modular-additive trajectory with a linear bound stabilizes.
The shifted quotient yields a monotone-potential proof of the bounded-quotient
phenomenon, previously discussed informally by Kodaxadev. -/
theorem bounded_stabilizes_late (a C : ℤ) (f : ℕ → ℤ)
    (hC : 0 ≤ C) (ha : 4*C+4 ≤ a)
    (hb : ∀ n, 0 ≤ f n ∧ f n ≤ C*((n : ℤ)+a+1))
    (hr : ∀ n, f (n+1) = f n + f n % ((n : ℤ)+a)) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = m*((n : ℤ)+a+1) := by
  let q := fun n : ℕ => f n / ((n : ℤ)+a+1)
  have hq (n : ℕ) : 0 ≤ q n ∧ q n ≤ C := by
    constructor
    · exact Int.ediv_nonneg (hb n).1 (by omega)
    · have hp : 0 < (n : ℤ)+a+1 := by omega
      have he := Int.mul_ediv_add_emod (f n) ((n : ℤ)+a+1)
      have hm := Int.emod_nonneg (f n) (ne_of_gt hp)
      have hu := (hb n).2
      by_contra hnot
      have hgt : C+1 ≤ q n := by omega
      have hmul := mul_le_mul_of_nonneg_right hgt (le_of_lt hp)
      dsimp [q] at hmul
      nlinarith
  have mono : Monotone q := monotone_nat_of_le_succ (fun n => by
    have h := shifted_step_mono ((n : ℤ)+a) (f n) (by omega) (hb n).1
      (show 2*q n ≤ (n : ℤ)+a by have := (hq n).2; omega)
    have hden : ((n+1 : ℕ) : ℤ)+a+1 = (n : ℤ)+a+2 := by push_cast; ring
    simpa only [q, hr n, hden] using h)
  obtain ⟨m, ⟨N, hN⟩, hmmax⟩ := Int.exists_greatest_of_bdd
    (P := fun m => ∃ n, q n = m)
    ⟨C, by rintro z ⟨n, rfl⟩; exact (hq n).2⟩ ⟨q 0, 0, rfl⟩
  have hm : 0 ≤ m := by simpa [hN] using (hq N).1
  have hmC : m ≤ C := by simpa [hN] using (hq N).2
  have hconstant (k : ℕ) : q (N+k) = m := by
    apply le_antisymm (hmmax _ ⟨N+k, rfl⟩)
    rw [← hN]
    exact mono (by omega)
  have ht := constant_shifted_quotient (a+(N : ℤ)) m (fun k => f (N+k)) hm
    (by omega)
    (by
      intro k
      convert hconstant k using 1; simp [q, Nat.cast_add, add_assoc, add_comm])
    (by
      intro k
      simpa [Nat.add_assoc, Nat.cast_add, add_assoc, add_comm, add_left_comm] using hr (N+k))
  refine ⟨m, N, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using ht k

/-- Even a negative initial value eventually becomes nonnegative. -/
theorem eventually_nonneg (a : ℤ) (f : ℕ → ℤ) (ha : 1 ≤ a)
    (hr : ∀ n, f (n+1) = f n + f n % ((n : ℤ)+a)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ f n := by
  have mono : Monotone f := monotone_nat_of_le_succ (fun n => by
    rw [hr]
    have hm := Int.emod_nonneg (f n) (by omega : (n : ℤ)+a ≠ 0)
    omega)
  obtain ⟨N, hN⟩ := exists_nat_gt (-2 * f 0)
  have hbase : f 0 ≤ f N := mono (by omega)
  have positive : ∃ M : ℕ, 0 ≤ f M := by
    by_cases hf : 0 ≤ f N
    · exact ⟨N, hf⟩
    · have hrepr : f N = ((N : ℤ)+a)*(-1) + (f N+((N : ℤ)+a)) := by ring
      have hrange : 0 ≤ f N+((N : ℤ)+a) ∧ f N+((N : ℤ)+a) < (N : ℤ)+a := by omega
      have hem : f N % ((N : ℤ)+a) = f N+((N : ℤ)+a) := by
        conv_lhs => rw [hrepr]
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrange.1 hrange.2]
      refine ⟨N+1, ?_⟩
      rw [hr, hem]
      omega
  obtain ⟨M, hM⟩ := positive
  exact ⟨M, fun n hn => hM.trans (mono hn)⟩

/-- A linear upper bound suffices for eventual exact linearity, without any
sign restriction on the initial value. This is conditional on the bound. -/
theorem bounded_stabilizes (a C : ℤ) (f : ℕ → ℤ)
    (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hb : ∀ n, f n ≤ C*((n : ℤ)+a+1))
    (hr : ∀ n, f (n+1) = f n + f n % ((n : ℤ)+a)) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = m*((n : ℤ)+a+1) := by
  obtain ⟨M, hM⟩ := eventually_nonneg a f ha hr
  obtain ⟨K, hK⟩ := exists_nat_gt (4*C+4)
  let J := M+K
  obtain ⟨m, N, hN⟩ := bounded_stabilizes_late (a+(J : ℤ)) C (fun n => f (J+n)) hC
    (by dsimp [J]; omega)
    (by
      intro n
      constructor
      · exact hM (J+n) (by dsimp [J]; omega)
      · simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using hb (J+n))
    (by
      intro n
      simpa [Nat.add_assoc, Nat.cast_add, add_assoc, add_comm, add_left_comm] using hr (J+n))
  refine ⟨m, J+N, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show J ≤ n by omega)
  have hk : N ≤ k := by omega
  simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using hN k hk

/-- The elementary increment bound gives an explicit quadratic envelope. -/
theorem quadratic_bound (a : ℤ) (f : ℕ → ℤ) (ha : 1 ≤ a)
    (hr : ∀ n, f (n+1) = f n + f n % ((n : ℤ)+a)) :
    ∀ n, 2*f n ≤ 2*f 0+(n : ℤ)*((n : ℤ)+2*a-3) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hmod := Int.emod_lt_of_pos (f n) (by omega : 0 < (n : ℤ)+a)
    have hmod' : f n % ((n : ℤ)+a) ≤ (n : ℤ)+a-1 := by omega
    rw [hr]
    push_cast
    nlinarith

/-- Unconditionally, the shifted quotient is monotone on a tail of every
integer orbit (including negative initial values). -/
theorem shifted_quotient_monotone_tail (a : ℤ) (f : ℕ → ℤ) (ha : 1 ≤ a)
    (hr : ∀ n, f (n+1) = f n + f n % ((n : ℤ)+a)) :
    ∃ N : ℕ, Monotone (fun k : ℕ => f (N+k) / (((N+k : ℕ) : ℤ)+a+1)) := by
  obtain ⟨M, hM⟩ := eventually_nonneg a f ha hr
  obtain ⟨K, hK⟩ := exists_nat_gt (f 0)
  let N := M+K
  have small (n : ℕ) (hn : N ≤ n) : 2*(f n / ((n : ℤ)+a+1)) ≤ (n : ℤ)+a := by
    have hKn : (K : ℤ) ≤ (n : ℤ) := by exact_mod_cast (show K ≤ n by dsimp [N] at hn; omega)
    have hquad := quadratic_bound a f ha hr n
    have hbound : 2*f n ≤ ((n : ℤ)+a)*((n : ℤ)+a+1) := by nlinarith [sq_nonneg a]
    have hp : 0 < (n : ℤ)+a+1 := by omega
    have he := Int.mul_ediv_add_emod (f n) ((n : ℤ)+a+1)
    have hm := Int.emod_nonneg (f n) (ne_of_gt hp)
    by_contra hnot
    have hgt : (n : ℤ)+a+1 ≤ 2*(f n / ((n : ℤ)+a+1)) := by omega
    have hmul := mul_le_mul_of_nonneg_right hgt (le_of_lt hp)
    nlinarith
  refine ⟨N, monotone_nat_of_le_succ (fun k => ?_)⟩
  have h := shifted_step_mono (((N+k : ℕ) : ℤ)+a) (f (N+k)) (by omega)
    (hM _ (by dsimp [N]; omega)) (small _ (by omega))
  have hind : N+(k+1) = (N+k)+1 := by omega
  have hden : (((N+k)+1 : ℕ) : ℤ)+a+1 = ((N+k : ℕ) : ℤ)+a+2 := by push_cast; ring
  simpa only [hind, hr (N+k), hden] using h

/-- A recurrent upper bound on the shifted quotient is enough; a uniform
upper bound need not be assumed. -/
theorem recurrent_bound_stabilizes (a C : ℤ) (f : ℕ → ℤ) (ha : 1 ≤ a)
    (hr : ∀ n, f (n+1) = f n + f n % ((n : ℤ)+a))
    (hrec : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n / ((n : ℤ)+a+1) ≤ C) :
    ∃ m : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = m*((n : ℤ)+a+1) := by
  obtain ⟨M, hmono⟩ := shifted_quotient_monotone_tail a f ha hr
  have hq (k : ℕ) : f (M+k) / (((M+k : ℕ) : ℤ)+a+1) ≤ C := by
    obtain ⟨n, hn, hCn⟩ := hrec (M+k)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ n by omega)
    exact (hmono (by omega : k ≤ j)).trans hCn
  let B := max C 0 + 1
  have hB : 0 ≤ B := by dsimp [B]; omega
  have hb (k : ℕ) : f (M+k) ≤ B*((k : ℤ)+(a+(M : ℤ))+1) := by
    have hp : 0 < ((M+k : ℕ) : ℤ)+a+1 := by omega
    have he := Int.mul_ediv_add_emod (f (M+k)) (((M+k : ℕ) : ℤ)+a+1)
    have hmod := Int.emod_lt_of_pos (f (M+k)) hp
    have hqk := hq k
    have hqB : f (M+k) / (((M+k : ℕ) : ℤ)+a+1) + 1 ≤ B := by
      simpa [B, add_comm] using
        (add_le_add_right (hq k) 1).trans (add_le_add_right (le_max_left C 0) 1)
    have hmul := mul_le_mul_of_nonneg_right hqB (le_of_lt hp)
    push_cast at *
    nlinarith
  obtain ⟨m, N, hN⟩ := bounded_stabilizes (a+(M : ℤ)) B (fun k => f (M+k))
    (by omega) hB hb
    (by
      intro k
      simpa [Nat.add_assoc, Nat.cast_add, add_assoc, add_comm, add_left_comm] using hr (M+k))
  refine ⟨m, M+N, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ n by omega)
  simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using hN k (by omega)

/-- Every trajectory is eventually exactly linear, or its shifted quotient
tends to positive infinity. This does not exclude the second alternative. -/
theorem stabilization_or_divergence (a : ℤ) (f : ℕ → ℤ) (ha : 1 ≤ a)
    (hr : ∀ n, f (n+1) = f n + f n % ((n : ℤ)+a)) :
    (∃ m : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = m*((n : ℤ)+a+1)) ∨
    (∀ C : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C < f n / ((n : ℤ)+a+1)) := by
  classical
  by_cases hs : ∃ m : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = m*((n : ℤ)+a+1)
  · exact Or.inl hs
  right
  intro C
  by_contra h
  push Not at h
  exact hs (recurrent_bound_stabilizes a C f ha hr h)

end A073117Research
