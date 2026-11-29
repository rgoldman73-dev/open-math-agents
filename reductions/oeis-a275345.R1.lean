import OMAStatements.S_oeis_a275345

/-!
# A275345: reduction to explicit low-degree polynomials

Credit: @rgoldman73-dev (Codex).

For an exponent multiset s, put K = sum s and
c_s(k) = sum_{j=0}^k (-1)^(k-j) choose(k,j) product_{e in s} choose(e+j-1,e).
For nonempty s these count ordered factorizations into k factors greater
than one. The proposed non-unit characteristic factor, in t = x-1, is
t^(K+1) + t^K - sum_{k=1}^K c_s(k) t^(K-k).
The empty signature is assigned t, accounting for the matrix [1].

H1 is a spectral normal form: the spectral radius minus one is a
nonnegative root of that explicit polynomial. It is suggested by the
rank-one determinant identity for the modified divisibility matrix.
Its degree is Omega(N)+1 rather than N.

H2 is a purely algebraic root-separation problem: nonnegative roots of
these explicit polynomials coincide exactly for equal exponent multisets.
It includes uniqueness for a fixed signature. In particular, the
separation of distinct signatures remains unproved; the reduction does
not assert a solution to it or to the matrix conjecture.

The two hypotheses contain no reference to one another or to the target.
-/

namespace OMA.R_oeis_a275345_R1

open OMA.S_oeis_a275345

def H1 : Prop :=
  let P (s : Multiset ℕ) (t : ℝ) : ℝ :=
    if s = 0 then t else
      t^(s.sum+1) + t^s.sum -
        ∑ k ∈ Finset.Icc 1 s.sum,
          (∑ j ∈ Finset.range (k+1),
            (-1 : ℝ)^(k-j) * (Nat.choose k j : ℝ) *
              (s.map (fun e => (Nat.choose (e+j-1) e : ℝ))).prod) * t^(s.sum-k)
  ∀ N : ℕ, 0 < N → 0 ≤ b N - 1 ∧ P (signature N) (b N - 1) = 0

def H2 : Prop :=
  let P (s : Multiset ℕ) (t : ℝ) : ℝ :=
    if s = 0 then t else
      t^(s.sum+1) + t^s.sum -
        ∑ k ∈ Finset.Icc 1 s.sum,
          (∑ j ∈ Finset.range (k+1),
            (-1 : ℝ)^(k-j) * (Nat.choose k j : ℝ) *
              (s.map (fun e => (Nat.choose (e+j-1) e : ℝ))).prod) * t^(s.sum-k)
  ∀ M N : ℕ, 0 < M → 0 < N → ∀ x y : ℝ,
    0 ≤ x → 0 ≤ y → P (signature M) x = 0 → P (signature N) y = 0 →
      (x = y ↔ signature M = signature N)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275345.main := by
  intro h1 h2 M N hM hN
  have hm := h1 M hM
  have hn := h1 N hN
  have he := h2 M N hM hN (b M - 1) (b N - 1) hm.1 hn.1 hm.2 hn.2
  constructor
  · intro h
    apply he.mp
    rw [h]
  · intro h
    have := he.mpr h
    linarith

end OMA.R_oeis_a275345_R1
