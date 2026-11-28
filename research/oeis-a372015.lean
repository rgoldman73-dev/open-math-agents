import OMAStatements.S_oeis_a372015
import Mathlib

/-!
Proof of John Tyler Rascoe's A372015 conjecture (July 30, 2024).
Source: https://oeis.org/A372015.

The enumeration is proved complete and without repetitions, then identified
with Mathlib's `Composition n` and all independent choices of colors. A
marked adjacent pair gives a left composition, a same-color pair, and a
right composition. Their generating functions are multiplied.

The first recurrence gives (1-3X+X²)G=(1-X)². The middle-pair recurrence
M(n+2)=M(n)+n+1 gives (1-X)²(1-X²)M=X². The product of the Fibonacci number
and its self-convolution satisfies the resulting fifth-order recurrence.
Equality of their power series proves the statement for every n.

The color convention and standard composition counts appear in Agarwal
(2000), OEIS A088305, and Hopkins–Wang, JIS 27 (2024), Article 24.7.8.
A375100 also records a bivariate generating function for this statistic.
The source review found no published proof of this exact Fibonacci-product
identity. These standard ingredients are not claimed as new results.
The enumeration correctness argument reuses our earlier A208354 proof.
-/

open OMA.S_oeis_a372015
namespace A372015Proof

-- The enumeration contains every composition exactly once.
lemma completions_sound (r k : ℕ) (hk : 0 < k) (l : List ℕ)
    (hl : l ∈ completions r k) :
    l ≠ [] ∧ (∀ x ∈ l, 0 < x) ∧ k ≤ l.headD 0 ∧ l.sum = r+k := by
  induction r generalizing k l with
  | zero =>
    simp only [completions, List.mem_singleton] at hl
    subst l
    simp [hk]
  | succ r ih =>
    simp only [completions, List.mem_append, List.mem_map] at hl
    rcases hl with hl | ⟨t, ht, rfl⟩
    · obtain ⟨hn, hp, hh, hs⟩ := ih (k+1) (by omega) l hl
      exact ⟨hn, hp, by omega, by omega⟩
    · obtain ⟨hn, hp, hh, hs⟩ := ih 1 (by omega) t ht
      refine ⟨by simp, ?_, by simp, ?_⟩
      · simpa using And.intro hk hp
      · simp only [List.sum_cons]
        omega

lemma positive_sum_zero (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) (hs : l.sum = 0) :
    l = [] := by
  have hlen := List.length_le_sum_of_one_le l hp
  apply List.length_eq_zero_iff.mp
  omega

lemma completions_complete (r k : ℕ) (hk : 0 < k) (l : List ℕ)
    (hn : l ≠ []) (hp : ∀ x ∈ l, 0 < x)
    (hh : k ≤ l.headD 0) (hs : l.sum = r+k) :
    l ∈ completions r k := by
  induction r generalizing k l with
  | zero =>
    cases l with
    | nil => contradiction
    | cons h t =>
      simp only [List.headD_cons, List.sum_cons, Nat.zero_add] at hh hs
      have ht : t.sum = 0 := by omega
      have hp' : ∀ x ∈ t, 0 < x := fun x hx => hp x (by simp [hx])
      have ht0 := positive_sum_zero t hp' ht
      subst t
      have he : h = k := by simpa using hs
      subst h
      simp [completions]
  | succ r ih =>
    cases l with
    | nil => contradiction
    | cons h t =>
      simp only [List.headD_cons, List.sum_cons] at hh hs
      simp only [completions, List.mem_append, List.mem_map]
      by_cases hkh : k < h
      · left
        apply ih (k+1) (by omega) (h::t) (by simp) hp
        · simpa using hkh
        · simp only [List.sum_cons]
          omega
      · have he : h = k := by omega
        subst h
        right
        refine ⟨t, ?_, rfl⟩
        have hp' : ∀ x ∈ t, 0 < x := fun x hx => hp x (by simp [hx])
        have hn' : t ≠ [] := by intro h; simp [h] at hs
        apply ih 1 (by omega) t hn' hp'
        · cases t with
          | nil => contradiction
          | cons h t => exact hp' h (by simp)
        · omega

lemma completions_nodup (r k : ℕ) (hk : 0 < k) : (completions r k).Nodup := by
  induction r generalizing k with
  | zero => simp [completions]
  | succ r ih =>
    rw [completions, List.nodup_append']
    refine ⟨ih (k+1) (by omega), (ih 1 (by omega)).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    rw [List.disjoint_left]
    intro l hl hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have hh := (completions_sound r (k+1) (by omega) (k::t) hl).2.2.1
    simp at hh

lemma compositions_spec (n : ℕ) :
    (compositions n).Nodup ∧
    ∀ l, l ∈ compositions n ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by
  cases n with
  | zero =>
    refine ⟨by simp [compositions], ?_⟩
    intro l
    constructor
    · intro hl
      have : l = [] := by simpa [compositions] using hl
      simp [this]
    · rintro ⟨hp, hs⟩
      simp [compositions, positive_sum_zero l hp hs]
  | succ n =>
    refine ⟨completions_nodup n 1 (by omega), ?_⟩
    intro l
    constructor
    · intro hl
      have hs := completions_sound n 1 (by omega) l hl
      exact ⟨hs.2.1, hs.2.2.2⟩
    · rintro ⟨hp, hs⟩
      have hn : l ≠ [] := by intro h; simp [h] at hs
      apply completions_complete n 1 (by omega) l hn hp
      · cases l with
        | nil => contradiction
        | cons h t => exact hp h (by simp)
      · exact hs

noncomputable def compEquiv (n : ℕ) : Composition n ≃ (compositions n).toFinset where
  toFun c := ⟨c.blocks, List.mem_toFinset.mpr ((compositions_spec n).2 _ |>.mpr
    ⟨fun _ h => c.blocks_pos h, c.blocks_sum⟩)⟩
  invFun l := ⟨l.val, fun h => ((compositions_spec n).2 _ |>.mp
    (List.mem_toFinset.mp l.property)).1 _ h,
    ((compositions_spec n).2 _ |>.mp (List.mem_toFinset.mp l.property)).2⟩
  left_inv c := by cases c; rfl
  right_inv l := by cases l; rfl

lemma coloredCount_mathlib (n : ℕ) : coloredCount n =
    ∑ c : Composition n, Fintype.card (∀ i : Fin c.length, Fin (c.blocksFun i)) := by
  classical
  have hprod (c : Composition n) :
      Fintype.card (∀ i : Fin c.length, Fin (c.blocksFun i)) = c.blocks.prod := by
    simp only [Fintype.card_pi, Fintype.card_fin]
    rw [← List.prod_ofFn, Composition.ofFn_blocksFun]
  simp_rw [hprod]
  rw [Fintype.sum_equiv (compEquiv n) (fun c => c.blocks.prod)
    (fun l => l.val.prod) (by intro c; rfl)]
  simp only [Finset.sum_coe_sort]
  exact (List.sum_toFinset (fun l : List ℕ => l.prod) (compositions_spec n).1).symm

def w (r k : ℕ) : ℕ := ((completions r k).map List.prod).sum

def uv : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => (2*(uv n).1+(uv n).2, (uv n).1+(uv n).2)

lemma w_eq (r k : ℕ) : w r k = (uv r).1 * k + (uv r).2 := by
  induction r generalizing k with
  | zero => simp [w, completions, uv]
  | succ r ih =>
    have h : w (r+1) k = w r (k+1) + k * w r 1 := by
      simp [w, completions, List.map_map, Function.comp_def, List.sum_map_mul_left]
    rw [h, ih, ih]
    simp only [uv]
    ring

lemma count_uv (n : ℕ) : coloredCount (n+1) = (uv n).1 + (uv n).2 := by
  simpa [coloredCount, compositions, w] using w_eq n 1

lemma count_rec (n : ℕ) :
    coloredCount (n+3) + coloredCount (n+1) = 3 * coloredCount (n+2) := by
  simp only [show n+3=(n+2)+1 by omega, show n+2=(n+1)+1 by omega, count_uv, uv]
  ring

lemma pair_range (n : ℕ) : pairChoices n = ∑ k ∈ Finset.range (n+1), min k (n-k) := by
  simp [pairChoices, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]

lemma pair_rec (n : ℕ) : pairChoices (n+2) = pairChoices n + n+1 := by
  rw [pair_range, pair_range, show n+2+1=(n+2)+1 by omega, Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.min_zero, add_zero]
  rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ']
  simp only [Nat.zero_min]
  have h : ∀ k ∈ Finset.range (n+1), min (k+1) (n+2-(k+1)) = min k (n-k)+1 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show n+2-(k+1)=(n-k)+1 by omega, Nat.add_min_add_right]
  simp_rw [Finset.sum_congr rfl h]
  simp [Finset.sum_add_distrib, Nat.add_assoc]

lemma conv_step (n : ℕ) : fibConvolution (n+1) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Nat.fib (p.1+1) * Nat.fib p.2 := by
  simp [fibConvolution, Finset.Nat.sum_antidiagonal_succ]

lemma conv_rec (n : ℕ) : fibConvolution (n+2) =
    fibConvolution (n+1) + fibConvolution n + Nat.fib (n+1) := by
  rw [show n+2=(n+1)+1 by omega, conv_step, Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.zero_add, Nat.fib_one, one_mul, Nat.add_assoc, Nat.fib_add_two,
    add_mul, Finset.sum_add_distrib]
  rw [← conv_step]
  unfold fibConvolution
  omega

open PowerSeries

def G : PowerSeries ℤ := mk fun n => (coloredCount n : ℤ)
def M : PowerSeries ℤ := mk fun n => (pairChoices n : ℤ)
def H : PowerSeries ℤ := mk fun n => (Nat.fib n * fibConvolution n : ℤ)
noncomputable def Q : PowerSeries ℤ := 1 - 3*X + X^2

lemma G_eq : Q * G = (1-X)^2 := by
  have lhs : Q * G = G - C 3*(G*X^1) + G*X^2 := by
    norm_num [Q, map_ofNat]; ring
  have rhs : ((1-X)^2 : PowerSeries ℤ) = C 1 - C 2*X^1 + X^2 := by
    norm_num [map_ofNat]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', G, coeff_mk, coeff_C,
    coeff_X_pow]
  by_cases hn : 3 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    have h := count_rec (n-3)
    have he : n-3+3=n := by omega
    have he1 : n-3+1=n-2 := by omega
    have he2 : n-3+2=n-1 := by omega
    rw [he,he1,he2] at h
    have hz : (coloredCount n:ℤ)+(coloredCount (n-2):ℤ)=3*(coloredCount (n-1):ℤ) := by exact_mod_cast h
    linarith
  · interval_cases n <;> norm_num [coloredCount, compositions, completions]

lemma M_eq : (1-X)^2 * (1-X^2) * M = X^2 := by
  have lhs : (1-X)^2 * (1-X^2) * M = M - C 2*(M*X^1) + C 2*(M*X^3) - M*X^4 := by
    norm_num [map_ofNat]; ring
  rw [lhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', M, coeff_mk, coeff_X_pow]
  by_cases hn : 4 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    have h0 := pair_rec (n-4)
    have h1 := pair_rec (n-3)
    have h2 := pair_rec (n-2)
    have e0 : n-4+2=n-2 := by omega
    have e1 : n-3+2=n-1 := by omega
    have e2 : n-2+2=n := by omega
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    omega
  · interval_cases n <;> norm_num [pairChoices, Finset.Nat.antidiagonal_zero,
      Finset.Nat.antidiagonal_succ]

lemma h_rec (n : ℕ) :
    (Nat.fib (n+5):ℤ) * fibConvolution (n+5)
      - 5 * (Nat.fib (n+4):ℤ) * fibConvolution (n+4)
      + 5 * (Nat.fib (n+3):ℤ) * fibConvolution (n+3)
      + 5 * (Nat.fib (n+2):ℤ) * fibConvolution (n+2)
      - 5 * (Nat.fib (n+1):ℤ) * fibConvolution (n+1)
      + (Nat.fib n:ℤ) * fibConvolution n = 0 := by
  simp only [Nat.fib_add_two, conv_rec, Nat.cast_add]
  ring

lemma H_eq : (1+X)*Q^2*H = X^2*(1-X) := by
  have lhs : (1+X)*Q^2*H = H - C 5*(H*X^1) + C 5*(H*X^2)
      + C 5*(H*X^3) - C 5*(H*X^4) + H*X^5 := by
    norm_num [Q, map_ofNat]; ring
  have rhs : (X^2*(1-X) : PowerSeries ℤ) = X^2-X^3 := by ring
  rw [lhs,rhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', H, coeff_mk, coeff_X_pow]
  by_cases hn : 5 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    have h := h_rec (n-5)
    have e5 : n-5+5=n := by omega
    have e4 : n-5+4=n-1 := by omega
    have e3 : n-5+3=n-2 := by omega
    have e2 : n-5+2=n-3 := by omega
    have e1 : n-5+1=n-4 := by omega
    rw [e5,e4,e3,e2,e1] at h
    linarith
  · interval_cases n <;> norm_num [fibConvolution, Finset.Nat.antidiagonal_zero,
      Finset.Nat.antidiagonal_succ, Nat.fib_add_two]

lemma series_eq : G * (M*G) = H := by
  have h : (1+X)*Q^2*(G*(M*G)) = X^2*(1-X) := by
    calc
      _ = (1+X)*(Q*G)^2*M := by ring
      _ = (1+X)*((1-X)^2)^2*M := by rw [G_eq]
      _ = (1-X)*((1-X)^2*(1-X^2)*M) := by ring
      _ = _ := by rw [M_eq]; ring
  have hn : (1+X)*Q^2 ≠ 0 := by
    intro hz
    have h0 := congrArg (coeff 0) hz
    norm_num [Q, coeff_mul, Finset.Nat.antidiagonal_zero] at h0
  exact mul_left_cancel₀ hn (h.trans H_eq.symm)

lemma total_eq (n : ℕ) : totalPairs n = Nat.fib n * fibConvolution n := by
  have h := congrArg (coeff n) series_eq
  simp only [coeff_mul, G, M, H, coeff_mk] at h
  exact_mod_cast h

end A372015Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372015.main := by
  intro n
  exact A372015Proof.total_eq (n+1)
