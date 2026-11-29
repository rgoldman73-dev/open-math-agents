import OMAStatements.S_oeis_a395605

namespace LucasPadic

def M : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]
def L (n : ℕ) : ℤ := Matrix.trace (M ^ n)
def x (k : ℕ) : ℤ := L (3 ^ k)

lemma trace_cube (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.trace (A ^ 3) = Matrix.trace A ^ 3 - 3 * Matrix.det A * Matrix.trace A := by
  simp only [pow_succ, pow_zero, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  norm_num
  ring

lemma x_rec (k : ℕ) : x (k+1) = x k ^ 3 + 3 * x k := by
  have hd : Matrix.det (M ^ (3^k)) = -1 := by
    rw [Matrix.det_pow]
    have hm : Matrix.det M = -1 := by norm_num [M, Matrix.det_fin_two]
    rw [hm]
    exact (show Odd (3^k) from (by decide : Odd (3:ℕ)).pow).neg_one_pow
  simp only [x, L, pow_succ 3 k, pow_mul]
  rw [trace_cube, hd]
  ring

lemma x_zero : x 0 = 1 := by norm_num [x,L,M,Matrix.trace_fin_two]
lemma x_one : x 1 = 4 := by rw [show 1 = 0+1 from rfl, x_rec, x_zero]; norm_num

lemma x_mod (k : ℕ) : x (k+1) % 9 = 4 := by
  induction k with
  | zero => rw [x_one]; norm_num
  | succ k ih =>
    rw [x_rec]
    norm_num [Int.add_emod, Int.mul_emod, pow_succ, pow_zero, ih]


def d (k : ℕ) : ℤ := x (k+1)^2 + x (k+1)*x k + x k^2 + 3
def q (k : ℕ) : ℤ := d k / 3

def v : ℕ → ℤ
  | 0 => 1
  | k+1 => v k * q k

lemma d_mod (k : ℕ) : d k % 9 = 6 := by
  cases k with
  | zero => norm_num [d, x_zero, x_one]
  | succ k =>
    unfold d
    norm_num [Int.add_emod, Int.mul_emod, pow_succ, pow_zero, x_mod]

lemma d_eq (k : ℕ) : d k = 3 * q k := by
  have h := d_mod k
  unfold q
  omega

lemma q_mod (k : ℕ) : q k % 3 = 2 := by
  have h := d_mod k
  unfold q
  omega

lemma delta (k : ℕ) : x (k+1) - x k = (3:ℤ)^(k+1) * v k := by
  induction k with
  | zero => norm_num [x_zero, x_one, v]
  | succ k ih =>
    have hr : x (k+1+1) - x (k+1) = (x (k+1) - x k) * d k := by
      rw [x_rec (k+1)]
      unfold d
      have hx := x_rec k
      linear_combination -hx
    rw [hr, ih, d_eq]
    simp only [v, pow_succ]
    ring

lemma quotient (k : ℕ) : (x (k+1) - x k) / (3:ℤ)^(k+1) = v k := by
  rw [delta, Int.mul_ediv_cancel_left]
  positivity

lemma not_stable : ¬ ∃ N : ℕ, ∀ k ≥ N,
    (x (k+1) - x k) / (3:ℤ)^(k+1) % 3 = 1 := by
  rintro ⟨N,h⟩
  have h0 := h N le_rfl
  have h1 := h (N+1) (by omega)
  rw [quotient] at h0 h1
  simp only [v] at h1
  rw [Int.mul_emod, h0, q_mod] at h1
  norm_num at h1

end LucasPadic

open LucasPadic

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395605.main) := by
  intro h
  have hs := (h 3 (by decide) (by decide) (by decide)).2
  apply not_stable
  change ∃ N : ℕ, ∀ k ≥ N,
    (x (k+1) - x k) / (3:ℤ)^(k+1) % 3 =
    (x 1 - x 0) / (3:ℤ)^1 % 3 at hs
  norm_num only [x_one, x_zero] at hs
  exact hs

