import OMAStatements.S_oeis_a208354
import Mathlib

/-!
Proof of Gregory L. Simay's A208354 conjecture (September 29, 2018).
Source: https://oeis.org/A208354.

The enumeration is proved to contain every positive composition exactly once.
Then its filtered counts are related to two small recursions. For the even-part
condition, the states record whether the exceptional even part has been used
and the parity of the current part. For the run condition, the states record
whether we are before, inside or after the run, and whether the current part
is still 1. Extending or ending a part gives the recursions.
A simultaneous linear invariant proves their initial-state counts equal.

Huang, Partially Palindromic Compositions, JIS 26 (2023), Article 23.4.1,
p.11, discusses A208354 in a different comparison involving partially
palindromic compositions. The source review found no proof of the exact
single-run-of-ones assertion proved here.
-/

open OMA.S_oeis_a208354

namespace A208354Proof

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

def count (f : List ℕ → Bool) (r k : ℕ) : ℕ :=
  ((completions r k).filter f).length

lemma count_zero (f : List ℕ → Bool) (k : ℕ) :
    count f 0 k = if f [k] then 1 else 0 := by
  cases h : f [k] <;> simp [count, completions, h]

@[simp] lemma count_false (r k : ℕ) : count (fun _ => false) r k = 0 := by
  simp [count]

lemma count_step (f : List ℕ → Bool) (r k : ℕ) :
    count f (r+1) k = count f r (k+1) + count (fun l => f (k::l)) r 1 := by
  simp [count, completions, List.filter_map, Function.comp_def]

def evenScan : Bool → List ℕ → Bool
  | _, [] => true
  | used, k :: l =>
      if k % 2 = 0 then !used && evenScan true l else evenScan used l

lemma evenScan_spec (l : List ℕ) :
    (evenScan true l = decide ((l.filter (fun k => k % 2 == 0)).length = 0)) ∧
    (evenScan false l = atMostOneEven l) := by
  induction l with
  | nil => simp [evenScan, atMostOneEven]
  | cons k l ih =>
    by_cases h : k % 2 = 0
    · simp [evenScan, atMostOneEven, h, ih.1]
    · simp [evenScan, atMostOneEven, h, ih.1, ih.2, atMostOneEven] at *

def ec : ℕ → Bool → Bool → ℕ
  | 0, used, odd => if used && !odd then 0 else 1
  | n+1, used, odd =>
      ec n used (!odd) + if used && !odd then 0 else ec n (used || !odd) true

lemma even_count (n k : ℕ) (used : Bool) :
    count (evenScan used) n k = ec n used (decide (k % 2 = 1)) := by
  induction n generalizing k used with
  | zero =>
    rw [count_zero]
    have h := Nat.mod_lt k (by omega : 0 < 2)
    by_cases hk : k % 2 = 0
    · cases used <;> simp [evenScan, ec, hk]
    · have hk1 : k % 2 = 1 := by omega
      cases used <;> simp [evenScan, ec, hk1]
  | succ n ih =>
    rw [count_step]
    have h := Nat.mod_lt k (by omega : 0 < 2)
    by_cases hk : k % 2 = 0
    · have hk1 : (k+1) % 2 = 1 := by omega
      cases used <;> simp [evenScan, ec, hk, hk1, ih]
    · have hk0 : (k+1) % 2 = 0 := by omega
      have hk1 : k % 2 = 1 := by omega
      cases used <;> simp [evenScan, ec, hk0, hk1, ih]

def rc : ℕ → ℕ → Bool → ℕ
  | 0, phase, singleton => if phase = 2 ∧ singleton = true then 0 else 1
  | n+1, phase, singleton =>
      rc n phase false +
        if singleton then
          if phase = 2 then 0 else rc n 1 true
        else rc n (if phase = 1 then 2 else phase) true

lemma run_count (n k phase : ℕ) (hk : 1 ≤ k) :
    count (oneRun phase) n k = rc n phase (decide (k = 1)) := by
  induction n generalizing k phase with
  | zero =>
    rw [count_zero]
    by_cases h : k = 1 <;> by_cases h2 : phase = 2 <;>
      simp [oneRun, rc, h, h2]
  | succ n ih =>
    rw [count_step, ih (k+1) phase (by omega)]
    have hk1 : k+1 ≠ 1 := by omega
    have hk0 : k ≠ 0 := by omega
    by_cases h : k = 1
    · by_cases h2 : phase = 2
      · simp [oneRun, rc, h, h2, count]
      · simp [oneRun, rc, h, h2, ih 1 1 (by omega)]
    · simp only [oneRun, h, if_false]
      rw [ih 1 _ (by omega)]
      simp [rc, hk0]

lemma counts_equal (n : ℕ) :
    rc n 0 true = ec n false true ∧
    rc n 0 false + ec n true true + ec n true false = ec n false true + ec n false false ∧
    rc n 1 true = ec n true true + ec n true false ∧
    rc n 1 false = ec n true true ∧
    rc n 2 true = ec n true false ∧
    rc n 2 false = ec n true true := by
  induction n with
  | zero => simp [rc, ec]
  | succ n ih =>
    simp only [rc, ec, Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true,
      Bool.or_false, Bool.or_true, Bool.false_eq_true, if_true, if_false]
    norm_num at *
    omega

end A208354Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a208354.main := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    change A208354Proof.count atMostOneEven n 1 = A208354Proof.count (oneRun 0) n 1
    have he : atMostOneEven = A208354Proof.evenScan false :=
      funext (fun l => (A208354Proof.evenScan_spec l).2.symm)
    rw [he, A208354Proof.even_count, A208354Proof.run_count _ _ _ (by omega)]
    simpa using (A208354Proof.counts_equal n).1.symm
