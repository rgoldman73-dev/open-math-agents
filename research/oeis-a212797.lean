import OMAStatements.S_oeis_a212797
import Mathlib

/-!
Proof of both Mathar (2018) identities for A212797.
Sources: https://oeis.org/A212797, https://oeis.org/A001108,
https://oeis.org/A001109 and https://oeis.org/A144133.

The statement uses the entries' established recurrence definitions and
Manyama's 2021 formula a(n)=2*n*A001108(n). The argument proves two auxiliary
identities by induction on those recurrences and substitutes them into the
conjectured expressions. This is an elementary sequence-identity proof;
it does not formalize the independent graph-theoretic counting formula.

The linked Ramaharo 2025 paper, arXiv:2508.17904, p.8, gives a related
empirical knot-table comparison, not these two identities. The related
2026 Gegenbauer preprint linked by A144133 was inaccessible during review.
-/

open OMA.S_oeis_a212797

namespace A212797Proof

lemma square_c (n : ℕ) : 2*squareTriIndex (n+1)+1 = 3*c (n+1)-c n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [squareTriIndex, c]
  | one => norm_num [squareTriIndex, c]
  | more n h0 h1 =>
    simp only [squareTriIndex, c] at *
    linarith

lemma g_c (n : ℕ) :
    16*g n = 3*((n : ℤ)+1)*c (n+2) - ((n : ℤ)+2)*c (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [g, c]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
      have h0 := ih k (by omega)
      have h1 := ih (k+1) (by omega)
      have h2 := ih (k+2) (by omega)
      have h3 := ih (k+3) (by omega)
      simp only [g, c] at *
      push_cast at *
      linear_combination 12*h3 - 38*h2 + 12*h1 - h0

lemma first_identity (k : ℕ) :
    a (k+1) = 16*c (k+2)+3*c (k+1)-16*(g (k+1)-6*g k)-((k : ℤ)+1) := by
  have hb := square_c k
  have h0 := g_c k
  have h1 := g_c (k+1)
  have hb' := congrArg (fun z : ℤ => ((k : ℤ)+1)*z) hb
  simp only [c, a] at *
  push_cast at *
  nlinarith only [hb', h0, h1]

lemma second_identity (k : ℕ) :
    a (k+3) = 3*g (k+2)-2*g (k+1)+3*g k-((k : ℤ)+3) := by
  have hb := square_c (k+2)
  have h0 := g_c k
  have h1 := g_c (k+1)
  have h2 := g_c (k+2)
  have hb' := congrArg (fun z : ℤ => ((k : ℤ)+3)*z) hb
  simp only [c, a, squareTriIndex] at *
  push_cast at *
  nlinarith only [hb', h0, h1, h2]

end A212797Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a212797.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    simpa [Nat.add_assoc] using A212797Proof.first_identity k
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    simpa [Nat.add_assoc] using A212797Proof.second_identity k
