import OMAStatements.S_oeis_a006502
import Mathlib

/-!
Proof of Mathar's A006502 generating-function conjecture.
Source: https://oeis.org/A006502; Carlitz's polynomial recurrence is recorded
with its corrected initial value in https://oeis.org/A259708.
Credit: @rgoldman73-dev (Codex).

The three leading diagonals satisfy a triangular system of recurrences.
Eliminating the first two gives the order-12 recurrence prescribed by the
conjectured denominator. Coefficient extraction then proves the formal
power-series identity at every index. Finite arithmetic is used only for
the initial coefficients, not as a substitute for the unbounded argument.
-/

namespace A006502Proof
open Polynomial
open OMA.S_oeis_a006502

lemma row_coeff (n k : ℕ) :
    (R (n+2)).coeff (k+2) =
      ((k:ℤ)+2)*(R (n+1)).coeff (k+2) +
      ((n:ℤ)+1-k)*(R (n+1)).coeff (k+1) +
      (R n).coeff (k+2) - 2*(R n).coeff (k+1) + (R n).coeff k := by
  have h : R (n+2) = C ((n:ℤ)+2)*(X*R (n+1)) +
      X*(R (n+1)).derivative - X*(X*(R (n+1)).derivative) +
      R n - C 2*(X*R n) + X*(X*R n) := by rw [R]; norm_num; ring
  rw [h]
  simp only [coeff_add, coeff_sub, coeff_C_mul, show k+2=(k+1)+1 from rfl,
    coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
  ring

lemma above (n k : ℕ) (h : n < k) : (R n).coeff k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [R, coeff_one, Nat.ne_of_gt h]
  | one => simp [R, coeff_X, show 1 ≠ k by omega]
  | more n ih₀ ih₁ =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    rw [row_coeff]
    rw [ih₁ (j+2) (by omega), ih₁ (j+1) (by omega),
      ih₀ (j+2) (by omega), ih₀ (j+1) (by omega), ih₀ j (by omega)]
    ring

noncomputable def d₀ (n : ℕ) : ℤ := (R n).coeff n
noncomputable def d₁ (n : ℕ) : ℤ := (R (n+1)).coeff n

lemma d₀_rec (n : ℕ) : d₀ (n+2) = d₀ (n+1)+d₀ n := by
  simp only [d₀]
  rw [row_coeff, above (n+1) (n+2) (by omega), above n (n+2) (by omega),
    above n (n+1) (by omega)]
  ring

lemma d₁_rec (n : ℕ) : d₁ (n+2) =
    2*d₁ (n+1)+((n:ℤ)+2)*d₀ (n+2)+d₁ n-2*d₀ (n+1) := by
  simp only [d₁, d₀]
  rw [show n+2+1=(n+1)+2 by omega, row_coeff]
  rw [above (n+1) (n+2) (by omega)]
  push_cast
  ring

lemma a_rec (n : ℕ) : a (n+2) =
    3*a (n+1)+((n:ℤ)+2)*d₁ (n+2)+a n-2*d₁ (n+1)+d₀ (n+2) := by
  simp only [a, d₁, d₀]
  rw [row_coeff]
  push_cast
  ring

lemma R₂ : R 2 = 1-X+2*X^2 := by norm_num [R]; ring
lemma R₃ : R 3 = 3*X+3*X^3 := by norm_num [R, derivative_mul, derivative_sub, derivative_add, derivative_pow]; ring

@[simp] lemma d₀_zero : d₀ 0 = 1 := by simp [d₀, R]
@[simp] lemma d₀_one : d₀ 1 = 1 := by simp [d₀, R]
@[simp] lemma d₁_zero : d₁ 0 = 0 := by simp [d₁, R]
@[simp] lemma d₁_one : d₁ 1 = -1 := by norm_num [d₁, R₂, coeff_one]
@[simp] lemma a_zero : a 0 = 1 := by norm_num [a, R₂]
@[simp] lemma a_one : a 1 = 3 := by norm_num [a, R₃]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
lemma a_order12 (n : ℕ) :
    a (n+12) - 10*a (n+11) + 34*a (n+10) - 32*a (n+9) - 54*a (n+8)
    + 94*a (n+7) + 50*a (n+6) - 94*a (n+5) - 54*a (n+4)
    + 32*a (n+3) + 34*a (n+2) + 10*a (n+1) + a n = 0 := by
  simp only [a_rec, d₁_rec, d₀_rec, Nat.cast_add, Nat.cast_ofNat]
  ring

end A006502Proof

namespace A006502Proof
open OMA.S_oeis_a006502 PowerSeries

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
lemma generating_function :
    (X^2+3*X-1)*(X^2+2*X-1)^2*(X^2+X-1)^3 * mk a =
      (1-7*X+18*X^2-10*X^3+5*X^4-15*X^5-39*X^6-20*X^7-3*X^8 : PowerSeries ℤ) := by
  have lhs : (X^2+3*X-1)*(X^2+2*X-1)^2*(X^2+X-1)^3 * mk a =
      mk a - C 10*(mk a*X^1) + C 34*(mk a*X^2) - C 32*(mk a*X^3) - C 54*(mk a*X^4) + C 94*(mk a*X^5) + C 50*(mk a*X^6) - C 94*(mk a*X^7) - C 54*(mk a*X^8) + C 32*(mk a*X^9) + C 34*(mk a*X^10) + C 10*(mk a*X^11) + mk a*X^12 := by
    norm_num [map_ofNat]; ring
  have rhs : (1-7*X+18*X^2-10*X^3+5*X^4-15*X^5-39*X^6-20*X^7-3*X^8 : PowerSeries ℤ) =
      X^0 - C 7*(X^1) + C 18*(X^2) - C 10*(X^3) + C 5*(X^4) - C 15*(X^5) - C 39*(X^6) - C 20*(X^7) - C 3*(X^8) := by
    norm_num [map_ofNat]
  rw [lhs,rhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  by_cases hn : 12 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    have h := a_order12 (n-12)
    have e1 : n-12+1=n-11 := by omega
    have e2 : n-12+2=n-10 := by omega
    have e3 : n-12+3=n-9 := by omega
    have e4 : n-12+4=n-8 := by omega
    have e5 : n-12+5=n-7 := by omega
    have e6 : n-12+6=n-6 := by omega
    have e7 : n-12+7=n-5 := by omega
    have e8 : n-12+8=n-4 := by omega
    have e9 : n-12+9=n-3 := by omega
    have e10 : n-12+10=n-2 := by omega
    have e11 : n-12+11=n-1 := by omega
    have e12 : n-12+12=n := by omega
    rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12] at h
    linarith
  · interval_cases n <;>
      norm_num [a_rec, d₁_rec, d₀_rec, a_zero, a_one, d₀_zero, d₀_one, d₁_zero, d₁_one]

end A006502Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a006502.main := A006502Proof.generating_function
