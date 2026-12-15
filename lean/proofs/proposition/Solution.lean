import Target
import Mathlib

-- The accepted output decreases up to its final letter.

theorem zhao_forbidden_cons_of_forbidden {word : List ℕ} (x : ℕ)
    (h : ZhaoTableFour.forbidden word) : ZhaoTableFour.forbidden (x :: word) := by
  rcases h with ⟨i, j, hij, hj, h₁, h₂⟩ | ⟨i, k, hik, h₁, h₂⟩
  · left
    refine ⟨⟨i.val + 1, by simp⟩, ⟨j.val + 1, by simp⟩,
      by simp only; omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · simpa [List.getElem!_cons_succ] using h₁
    · simpa [List.getElem!_cons_succ] using h₂
  · right
    refine ⟨⟨i.val + 1, by simp⟩, ⟨k.val + 1, by simp⟩,
      by simp only; omega, ?_, ?_⟩
    · simpa [List.getElem!_cons_succ] using h₁
    · simpa [List.getElem!_cons_succ] using h₂

theorem zhao_pop_requires_smaller_input {x y : ℕ} {rest : List ℕ}
    (hvalid : ¬ ZhaoTableFour.forbidden (y :: rest))
    (hpush : ZhaoTableFour.forbidden (x :: y :: rest)) : x < y := by
  rcases hpush with ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hnext, h₁, h₂⟩ |
    ⟨⟨i, hi⟩, ⟨k, hk⟩, hik, h₁, h₂⟩
  · simp only at hij hnext h₁ h₂
    have hi' : i = 0 := by
      by_contra hne
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      apply hvalid
      left
      refine ⟨⟨i, by simp only [List.length_cons] at hi ⊢; omega⟩,
        ⟨j, by simp only [List.length_cons] at hj ⊢; omega⟩,
        by simp only; omega, by simp only [List.length_cons] at hnext ⊢; omega, ?_, ?_⟩
      · simpa only [List.getElem!_cons_succ] using h₁
      · simpa only [List.getElem!_cons_succ] using h₂
    subst i
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at h₁ h₂
    by_cases hjz : j = 0
    · simpa only [hjz, List.getElem!_cons_zero] using h₁
    · by_contra! hxy
      apply hvalid
      left
      refine ⟨⟨0, by simp⟩, ⟨j, by simp only [List.length_cons] at hj ⊢; omega⟩,
        by simp only; omega, by simp only [List.length_cons] at hnext ⊢; omega, ?_, h₂⟩
      simpa only [List.getElem!_cons_zero] using hxy.trans_lt h₁
  · simp only at hik h₁ h₂
    have hi' : i = 0 := by
      by_contra hne
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      apply hvalid
      right
      refine ⟨⟨i, by simp only [List.length_cons] at hi ⊢; omega⟩,
        ⟨k, by simp only [List.length_cons] at hk ⊢; omega⟩,
        by simp only; omega, ?_, ?_⟩
      · simpa only [List.getElem!_cons_succ] using h₁
      · simpa only [List.getElem!_cons_succ] using h₂
    subst i
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at h₁ h₂
    exact h₁.trans h₂

theorem zhao_push_preserves_valid_stack {x : ℕ} {word : List ℕ}
    (hvalid : ¬ ZhaoTableFour.forbidden word) :
    ¬ ZhaoTableFour.forbidden (ZhaoTableFour.push x word).2 := by
  induction word with
  | nil =>
    simp only [ZhaoTableFour.push]
    rintro (⟨i, j, hij, hj, _, _⟩ | ⟨i, k, hik, _, _⟩)
    · have := j.isLt
      simp only [List.length_cons, List.length_nil] at this hj
      omega
    · have := k.isLt
      simp only [List.length_cons, List.length_nil] at this
      omega
  | cons y rest ih =>
    have htail : ¬ ZhaoTableFour.forbidden rest := fun h => hvalid (zhao_forbidden_cons_of_forbidden y h)
    by_cases h : ZhaoTableFour.forbidden (x :: y :: rest)
    · simpa only [ZhaoTableFour.push, ite_eq_left h] using ih htail
    · simpa only [ZhaoTableFour.push, ite_eq_right h] using h

theorem zhao_popped_letters_gt_input {x : ℕ} {word : List ℕ}
    (hvalid : ¬ ZhaoTableFour.forbidden word) :
    ∀ y ∈ (ZhaoTableFour.push x word).1, x < y := by
  induction word with
  | nil => simp [ZhaoTableFour.push]
  | cons y rest ih =>
    have htail : ¬ ZhaoTableFour.forbidden rest := fun h => hvalid (zhao_forbidden_cons_of_forbidden y h)
    by_cases h : ZhaoTableFour.forbidden (x :: y :: rest)
    · simp only [ZhaoTableFour.push, ite_eq_left h, List.mem_cons]
      rintro z (rfl | hz)
      · exact zhao_pop_requires_smaller_input hvalid h
      · exact ih htail z hz
    · simp [ZhaoTableFour.push, h]

private theorem push_perm (x : ℕ) (stack : List ℕ) :
    (x :: stack).Perm ((ZhaoTableFour.push x stack).1 ++ (ZhaoTableFour.push x stack).2) := by
  induction stack with
  | nil => simp [ZhaoTableFour.push]
  | cons y rest ih =>
    by_cases h : ZhaoTableFour.forbidden (x :: y :: rest)
    · simpa [ZhaoTableFour.push, h] using (List.Perm.swap y x rest).trans (ih.cons y)
    · simp [ZhaoTableFour.push, h]

private theorem process_perm (input stack : List ℕ) :
    (input ++ stack).Perm (ZhaoTableFour.process input stack) := by
  induction input generalizing stack with
  | nil => simp [ZhaoTableFour.process]
  | cons x input ih =>
    let p := (ZhaoTableFour.push x stack).1
    let s := (ZhaoTableFour.push x stack).2
    have move : (x :: (input ++ stack)).Perm (input ++ (x :: stack)) :=
      List.perm_cons_append_cons _ (.refl _)
    have packed : (input ++ (x :: stack)).Perm (input ++ (p ++ s)) :=
      (push_perm x stack).append_left input
    have swap : (input ++ (p ++ s)).Perm (p ++ (input ++ s)) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := input) (l₂ := p)).append_right s
    exact move.trans (packed.trans (swap.trans ((ih s).append_left p)))

private theorem new_input_in_stack (x : ℕ) (stack : List ℕ) :
    x ∈ (ZhaoTableFour.push x stack).2 := by
  induction stack with
  | nil => simp [ZhaoTableFour.push]
  | cons y rest ih =>
    by_cases h : ZhaoTableFour.forbidden (x :: y :: rest)
    · simpa [ZhaoTableFour.push, h] using ih
    · simp [ZhaoTableFour.push, h]

private theorem append_left_bang {a b : List ℕ} {i : ℕ} (h : i < a.length) :
    (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) i (by simp only [List.length_append]; omega),
    getElem!_pos a i h, List.getElem_append_left h]

private theorem append_right_bang {a b : List ℕ} {i : ℕ} (h : a.length ≤ i)
    (hi : i < (a ++ b).length) : (a ++ b)[i]! = b[i - a.length]! := by
  rw [getElem!_pos (a ++ b) i hi,
    getElem!_pos b (i - a.length) (by simp only [List.length_append] at hi; omega),
    List.getElem_append_right h]

private theorem tail_avoids231 {a b : List ℕ}
    (h : ¬ ZhaoTableFour.containsClassical231 (a ++ b)) :
    ¬ ZhaoTableFour.containsClassical231 b := by
  rintro ⟨i, j, k, hij, hjk, h₁, h₂⟩
  apply h
  have pos (q : Fin b.length) : a.length + q.val < (a ++ b).length := by simp
  have reindex (q : Fin b.length) : (a ++ b)[a.length + q.val]! = b[q.val]! := by
    rw [append_right_bang (by omega) (pos q), Nat.add_sub_cancel_left]
  refine ⟨⟨a.length + i.val, pos i⟩, ⟨a.length + j.val, pos j⟩, ⟨a.length + k.val, pos k⟩,
    by simp only; omega, by simp only; omega, ?_, ?_⟩
  · simpa only [reindex] using h₁
  · simpa only [reindex] using h₂

private theorem nodup_index_ne {a : List ℕ} (hn : a.Nodup) {i j : ℕ}
    (hi : i < a.length) (hj : j < a.length) (hne : i ≠ j) : a[i]! ≠ a[j]! := by
  rw [getElem!_pos a i hi, getElem!_pos a j hj]
  exact fun eq => hne (hn.getElem_inj_iff.mp eq)

private theorem drain_desc {stack : List ℕ} (hn : stack.Nodup)
    (hstack : ¬ ZhaoTableFour.forbidden stack)
    (havoid : ¬ ZhaoTableFour.containsClassical231 stack) (i : ℕ) (hi : i + 2 < stack.length) :
    stack[i + 1]! < stack[i]! := by
  let a := stack[i]!
  let b := stack[i + 1]!
  let c := stack[i + 2]!
  change b < a
  have hn₁ : a ≠ b := nodup_index_ne hn (by omega) (by omega) (by omega)
  have hn₂ : c ≠ a := nodup_index_ne hn (by omega) (by omega) (by omega)
  have hn₃ : b ≠ c := nodup_index_ne hn (by omega) (by omega) (by omega)
  by_contra! he
  have hab : a < b := lt_of_le_of_ne he hn₁
  have hca : a < c := by
    apply lt_of_le_of_ne _ hn₂.symm
    by_contra! hca
    exact havoid ⟨⟨i, by omega⟩, ⟨i+1, by omega⟩, ⟨i+2, hi⟩,
      by simp only; omega, by simp only; omega, hca, hab⟩
  have hbc : b < c := by
    apply lt_of_le_of_ne _ hn₃
    by_contra! hbc
    exact hstack (Or.inr ⟨⟨i, by omega⟩, ⟨i+2, hi⟩, by simp only; omega, hca, hbc⟩)
  exact hstack (Or.inl ⟨⟨i, by omega⟩, ⟨i+1, by omega⟩,
    by simp only; omega, by exact hi, hab, hbc⟩)

private theorem prefix_pop_desc {p r : List ℕ} {x i : ℕ}
    (hx : x ∈ r) (hp : ∀ y ∈ p, x < y) (hn : (p ++ r).Nodup)
    (ha : ¬ ZhaoTableFour.containsClassical231 (p ++ r))
    (hi : i < p.length) (hj : i + 1 < (p ++ r).length) :
    (p ++ r)[i + 1]! < (p ++ r)[i]! := by
  have hi' : i < (p ++ r).length := by omega
  have vgt : x < (p ++ r)[i]! := by
    rw [append_left_bang hi]
    exact hp _ (by rw [getElem!_pos p i hi]; exact List.mem_of_getElem rfl)
  obtain ⟨k, hk, hval⟩ := List.mem_iff_getElem.mp hx
  have hk' : p.length + k < (p ++ r).length := by simp [hk]
  have hval' : (p ++ r)[p.length + k]! = x := by
    rw [append_right_bang (by omega) hk', Nat.add_sub_cancel_left, getElem!_pos r k hk, hval]
  by_contra! he
  have hv : (p ++ r)[i]! < (p ++ r)[i + 1]! :=
    lt_of_le_of_ne he (nodup_index_ne hn hi' hj (by omega))
  have hlt : i + 1 < p.length + k := by
    by_contra! hge
    have heq : i + 1 = p.length + k := by omega
    rw [heq, hval'] at hv
    omega
  apply ha
  exact ⟨⟨i, hi'⟩, ⟨i + 1, hj⟩, ⟨p.length + k, hk'⟩,
    by simp only; omega, hlt, by simpa only [hval'] using vgt, hv⟩

theorem zhao_sorted_output_descends_until_last {input stack : List ℕ}
    (hn : (input ++ stack).Nodup) (hs : ¬ ZhaoTableFour.forbidden stack)
    (ha : ¬ ZhaoTableFour.containsClassical231 (ZhaoTableFour.process input stack)) :
    ∀ i, i + 2 < (ZhaoTableFour.process input stack).length →
      (ZhaoTableFour.process input stack)[i + 1]! < (ZhaoTableFour.process input stack)[i]! := by
  induction input generalizing stack with
  | nil =>
    exact drain_desc hn hs ha
  | cons x input ih =>
    let p := (ZhaoTableFour.push x stack).1
    let s := (ZhaoTableFour.push x stack).2
    let r := ZhaoTableFour.process input s
    have hn' : (p ++ r).Nodup := (process_perm _ _).nodup_iff.mp hn
    change ¬ ZhaoTableFour.containsClassical231 (p ++ r) at ha
    have hnr : r.Nodup := hn'.sublist (List.sublist_append_right p r)
    have hx : x ∈ r :=
      (process_perm input s).mem_iff.mp (List.mem_append_right input (new_input_in_stack x stack))
    intro i hi
    change i + 2 < (p ++ r).length at hi
    change (p ++ r)[i + 1]! < (p ++ r)[i]!
    by_cases hp : i < p.length
    · exact prefix_pop_desc hx (zhao_popped_letters_gt_input hs) hn' ha hp (by omega)
    · have hs' := zhao_push_preserves_valid_stack (x := x) hs
      have ihDesc := ih ((process_perm input s).nodup_iff.mpr hnr) hs' (tail_avoids231 ha)
      rw [append_right_bang (by omega) (by omega), append_right_bang (by omega) (by omega)]
      rw [show i + 1 - p.length = i - p.length + 1 by omega]
      apply ihDesc (i - p.length)
      change i - p.length + 2 < r.length
      simp only [List.length_append] at hi
      omega

theorem zhao_prefix_strict {word : List ℕ}
    (h : ∀ i, i + 2 < word.length → word[i + 1]! < word[i]!)
    (i j : ℕ) (hij : i < j) (hj : j + 1 < word.length) : word[j]! < word[i]! := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i
      exact h j hj
    · exact (h j hj).trans (ih (by omega) (by omega))

private theorem desc_prefix_avoids231 {word : List ℕ}
    (h : ∀ i, i + 2 < word.length → word[i + 1]! < word[i]!) :
    ¬ ZhaoTableFour.containsClassical231 word := by
  rintro ⟨i, j, k, hij, hjk, hl, hh⟩
  have hk := k.isLt
  exact (zhao_prefix_strict h i.val j.val hij (by omega)).not_gt hh

theorem zhao_sorts_iff_output_descends_until_last {input : List ℕ} (hn : input.Nodup) :
    ¬ ZhaoTableFour.containsClassical231 (ZhaoTableFour.process input []) ↔
    ∀ i, i + 2 < (ZhaoTableFour.process input []).length →
      (ZhaoTableFour.process input [])[i + 1]! < (ZhaoTableFour.process input [])[i]! := by
  refine ⟨zhao_sorted_output_descends_until_last (by simpa using hn) ?_, desc_prefix_avoids231⟩
  rintro (⟨i, _, _, _, _, _⟩ | ⟨i, _, _, _, _⟩)
  all_goals exact i.elim0

theorem zhao_desc_iff_pairwise_dropLast (word : List ℕ) :
    (∀ i, i + 2 < word.length → word[i+1]! < word[i]!) ↔
      word.dropLast.Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hlt
    have hlen := List.length_dropLast (xs := word)
    have hi' : i < word.length := by omega
    have hj' : j < word.length := by omega
    have hh := zhao_prefix_strict h i j hlt (by omega)
    simpa only [List.getElem_dropLast, getElem!_pos word i hi', getElem!_pos word j hj'] using hh
  · intro h i hi
    have hlen := List.length_dropLast (xs := word)
    have hl : i < word.dropLast.length := by omega
    have hr : i + 1 < word.dropLast.length := by omega
    have hh := h i (i+1) hl hr (by omega)
    simp only [List.getElem_dropLast] at hh
    rw [getElem!_pos word i (by omega), getElem!_pos word (i + 1) (by omega)]
    exact hh

-- The stack retains the order of letters already on it.

def zhaoStackTrace : List ℕ → List ℕ → List ℕ × List ℕ
  | [], stack => ([], stack)
  | x :: input, stack =>
    let pushed := ZhaoTableFour.push x stack
    let remainder := zhaoStackTrace input pushed.2
    (pushed.1 ++ remainder.1, remainder.2)

theorem zhao_stackTrace_process (input stack : List ℕ) :
    ZhaoTableFour.process input stack = (zhaoStackTrace input stack).1 ++ (zhaoStackTrace input stack).2 := by
  induction input generalizing stack with
  | nil => rfl
  | cons x input ih =>
    simp only [ZhaoTableFour.process, zhaoStackTrace, List.append_assoc]
    rw [ih]

private theorem step_sublist (x : ℕ) (stack : List ℕ) :
    ∃ saved : List ℕ, stack = (ZhaoTableFour.push x stack).1 ++ saved ∧
      (ZhaoTableFour.push x stack).2 = x :: saved := by
  induction stack with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons u stack ih =>
    by_cases h : ZhaoTableFour.forbidden (x :: u :: stack)
    · obtain ⟨saved, h₁, h₂⟩ := ih
      refine ⟨saved, ?_, ?_⟩
      · simpa [ZhaoTableFour.push, h] using h₁
      · simpa [ZhaoTableFour.push, h] using h₂
    · exact ⟨u :: stack, by simp [ZhaoTableFour.push, h], by simp [ZhaoTableFour.push, h]⟩

theorem zhao_stack_sublist_of_output (input stack : List ℕ) :
    stack.Sublist (ZhaoTableFour.process input stack) := by
  induction input generalizing stack with
  | nil => simp [ZhaoTableFour.process]
  | cons x input ih =>
    obtain ⟨saved, h₁, h₂⟩ := step_sublist x stack
    have hsub := ih (x :: saved)
    have h := (List.Sublist.cons x (.refl saved)).trans hsub
    have hh := h.append_left (ZhaoTableFour.push x stack).1
    simpa only [ZhaoTableFour.process, h₂, ← h₁] using hh

theorem zhao_process_append (pre post stack : List ℕ) :
    ZhaoTableFour.process (pre ++ post) stack =
      (zhaoStackTrace pre stack).1 ++ ZhaoTableFour.process post (zhaoStackTrace pre stack).2 := by
  induction pre generalizing stack with
  | nil => rfl
  | cons x pre ih =>
    simp only [List.cons_append, ZhaoTableFour.process, zhaoStackTrace, List.append_assoc, ih]

theorem zhao_no_rising_pair_before_third {word : List ℕ} {x u b : ℕ}
    (hdesc : ∀ i, i + 2 < word.length → word[i+1]! < word[i]!)
    (hsub : [x, u, b].Sublist word) : u < x := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let i := f 0
  let j := f 1
  let k := f 2
  have hi : word[i.val]! = x := by
    rw [getElem!_pos word i.val i.isLt]
    exact (hf 0).symm
  have hj : word[j.val]! = u := by
    rw [getElem!_pos word j.val j.isLt]
    exact (hf 1).symm
  have hij : i < j := f.strictMono (show (0 : Fin 3) < 1 by decide)
  have hjk : j < k := f.strictMono (show (1 : Fin 3) < 2 by decide)
  have hk := k.isLt
  have h := zhao_prefix_strict hdesc i.val j.val (show i.val < j.val from hij)
    (by have := (show j.val < k.val from hjk); omega)
  rw [hi, hj] at h
  exact h

theorem zhao_remaining_active_must_precede_minimum {pre post stack : List ℕ} {x u b : ℕ}
    (hdesc : ∀ i, i + 2 < (ZhaoTableFour.process (pre ++ x :: post) stack).length →
      (ZhaoTableFour.process (pre ++ x :: post) stack)[i+1]! <
        (ZhaoTableFour.process (pre ++ x :: post) stack)[i]!)
    (hstack : [x, u, b].Sublist
      (ZhaoTableFour.push x (zhaoStackTrace pre stack).2).2) : u < x := by
  apply zhao_no_rising_pair_before_third hdesc
  rw [zhao_process_append]
  simp only [ZhaoTableFour.process]
  exact (hstack.trans (zhao_stack_sublist_of_output _ _)).trans
    ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))

-- The minimum removes the active stack down to the previously processed letters.

private def newRisingPair (x : ℕ) (stack : List ℕ) : Prop :=
  ∃ j : ℕ, j + 1 < stack.length ∧ x < stack[j]! ∧ stack[j]! < stack[j+1]!

private def newInsideValue (x : ℕ) (stack : List ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < stack.length ∧ x < stack[k]! ∧ stack[k]! < stack[0]!

private theorem forbidden_push_iff {x : ℕ} {stack : List ℕ}
    (hvalid : ¬ ZhaoTableFour.forbidden stack) :
    ZhaoTableFour.forbidden (x :: stack) ↔ newRisingPair x stack ∨ newInsideValue x stack := by
  constructor
  · rintro (⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hnext, h₁, h₂⟩ |
      ⟨⟨i, hi⟩, ⟨k, hk⟩, hik, h₁, h₂⟩)
    · simp only at hij hnext h₁ h₂
      simp only [List.length_cons] at hi hj hnext
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      by_cases hiz : i = 0
      · subst i
        exact Or.inl ⟨j, by omega, by simpa only [List.getElem!_cons_zero, List.getElem!_cons_succ] using h₁,
          by simpa only [List.getElem!_cons_succ] using h₂⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hiz
        apply (hvalid (Or.inl ?_)).elim
        refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, by simp only; omega, by simp only; omega, ?_, ?_⟩
        · simpa only [List.getElem!_cons_succ] using h₁
        · simpa only [List.getElem!_cons_succ] using h₂
    · simp only at hik h₁ h₂
      simp only [List.length_cons] at hi hk
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      by_cases hiz : i = 0
      · subst i
        exact Or.inr ⟨k, by omega, by omega,
          by simpa only [List.getElem!_cons_zero, List.getElem!_cons_succ] using h₁,
          by simpa only [List.getElem!_cons_succ] using h₂⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hiz
        apply (hvalid (Or.inr ?_)).elim
        refine ⟨⟨i, by omega⟩, ⟨k, by omega⟩, by simp only; omega, ?_, ?_⟩
        · simpa only [List.getElem!_cons_succ] using h₁
        · simpa only [List.getElem!_cons_succ] using h₂
  · rintro (⟨j, hj, h₁, h₂⟩ | ⟨k, hk, hk', h₁, h₂⟩)
    · left
      refine ⟨⟨0, by simp⟩, ⟨j+1, by simp only [List.length_cons]; omega⟩,
        by simp, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · simpa only [List.getElem!_cons_zero, List.getElem!_cons_succ] using h₁
      · simpa only [List.getElem!_cons_succ] using h₂
    · right
      refine ⟨⟨0, by simp⟩, ⟨k+1, by simp only [List.length_cons]; omega⟩,
        by simp only; omega, ?_, ?_⟩
      · simpa only [List.getElem!_cons_zero, List.getElem!_cons_succ] using h₁
      · simpa only [List.getElem!_cons_succ] using h₂

private theorem pop_two_larger {x u v : ℕ} {tail : List ℕ}
    (hu : x < u) (hv : x < v) (hne : u ≠ v) :
    ZhaoTableFour.forbidden (x :: u :: v :: tail) := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp, by simp, hu, huv⟩
  · exact Or.inr ⟨⟨0, by simp⟩, ⟨2, by simp⟩, by simp, hv, hvu⟩

private theorem later_larger_is_bottom {x b : ℕ} {guards : List ℕ}
    (hg : ∀ g ∈ guards, g < x) {i : ℕ} (hi : i < (guards ++ [b]).length)
    (hv : x < (guards ++ [b])[i]!) :
    i = guards.length ∧ x < b := by
  have hi' : i < guards.length + 1 := by simpa using hi
  by_cases hl : i < guards.length
  · have he : (guards ++ [b])[i]! = guards[i] := by
      rw [getElem!_pos (guards ++ [b]) i hi, List.getElem_append_left hl]
    rw [he] at hv
    exact (not_lt_of_ge (hg _ (List.mem_of_getElem rfl)).le hv).elim
  · have he : i = guards.length := by omega
    subst i
    rw [getElem!_pos (guards ++ [b]) guards.length (by simp),
      List.getElem_append_right (Nat.le_refl _)] at hv
    simp at hv
    exact ⟨rfl, hv⟩

theorem zhao_single_larger_pop_iff {x u b : ℕ} {guards : List ℕ}
    (hu : x < u) (hg : ∀ g ∈ guards, g < x)
    (hvalid : ¬ ZhaoTableFour.forbidden (u :: (guards ++ [b]))) :
    ZhaoTableFour.forbidden (x :: u :: (guards ++ [b])) ↔
      (x < b ∧ b < u) ∨ (guards = [] ∧ u < b) := by
  rw [forbidden_push_iff hvalid]
  constructor
  · rintro (⟨j, hj, h₁, h₂⟩ | ⟨k, hk, hk', h₁, h₂⟩)
    · by_cases hz : j = 0
      · subst j
        simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at h₂
        have h := later_larger_is_bottom hg (i := 0)
          (by simp) (hu.trans h₂)
        have hnil := List.length_eq_zero_iff.mp h.1.symm
        subst guards
        exact Or.inr ⟨rfl, h₂⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        simp only [List.getElem!_cons_succ] at h₁ h₂
        have hw : j + 1 < (guards ++ [b]).length := by simpa using hj
        have h := later_larger_is_bottom hg (i := j) (by omega) h₁
        simp at hw
        omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at h₁ h₂
      have hk'' : k < (guards ++ [b]).length := by simpa using hk'
      obtain ⟨rfl, hb⟩ := later_larger_is_bottom hg hk'' h₁
      rw [getElem!_pos (guards ++ [b]) guards.length (by simp),
        List.getElem_append_right (Nat.le_refl _)] at h₂
      simp at h₂
      exact Or.inl ⟨hb, h₂⟩
  · rintro (⟨hb, hbu⟩ | ⟨rfl, hub⟩)
    · right
      refine ⟨guards.length + 1, by omega, by simp, ?_, ?_⟩
      all_goals
        simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
        rw [getElem!_pos (guards ++ [b]) guards.length (by simp),
          List.getElem_append_right (Nat.le_refl _)]
        simp [hb, hbu]
    · exact Or.inl ⟨0, by simp, hu, hub⟩

theorem zhao_guard_only_push_allowed {x b : ℕ} {guards : List ℕ}
    (hg : ∀ g ∈ guards, g < x) (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b])) :
    ¬ ZhaoTableFour.forbidden (x :: (guards ++ [b])) := by
  rw [forbidden_push_iff hvalid]
  rintro (⟨i, hi, h₁, h₂⟩ | ⟨i, hi, hi', h₁, h₂⟩)
  · have hl : i < (guards ++ [b]).length := by omega
    have h := (later_larger_is_bottom hg hl h₁).1
    simp only [List.length_append, List.length_singleton] at hi
    omega
  · have hl : 0 < (guards ++ [b]).length := by simp
    have h := later_larger_is_bottom hg hl (h₁.trans h₂)
    simp only [List.length_append, List.length_singleton] at hi'
    omega

private theorem guard_push_eq {x b : ℕ} {guards : List ℕ}
    (hg : ∀ g ∈ guards, g < x) (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b])) :
    ZhaoTableFour.push x (guards ++ [b]) = ([], x :: (guards ++ [b])) := by
  have hx := zhao_guard_only_push_allowed hg hvalid
  cases guards with
  | nil =>
    change ¬ ZhaoTableFour.forbidden [x, b] at hx
    simp [ZhaoTableFour.push, hx]
  | cons g rest =>
    change ¬ ZhaoTableFour.forbidden (x :: g :: (rest ++ [b])) at hx
    simp [ZhaoTableFour.push, hx]

theorem zhao_minimum_flush_iff {x b : ℕ} {active guards : List ℕ}
    (hn : active.Nodup) (ha : ∀ u ∈ active, x < u) (hg : ∀ g ∈ guards, g < x)
    (hvalid : ¬ ZhaoTableFour.forbidden (active ++ guards ++ [b])) :
    ZhaoTableFour.push x (active ++ guards ++ [b]) =
      (active, x :: (guards ++ [b])) ↔
      ∀ u, active.getLast? = some u → (x < b ∧ b < u) ∨ (guards = [] ∧ u < b) := by
  induction active with
  | nil =>
    have hs : ¬ ZhaoTableFour.forbidden (guards ++ [b]) := by simpa using hvalid
    simp [guard_push_eq hg hs]
  | cons u active ih =>
    have hu : x < u := ha u (by simp)
    have hs : ¬ ZhaoTableFour.forbidden (active ++ guards ++ [b]) :=
      fun h => hvalid (zhao_forbidden_cons_of_forbidden u h)
    have htail := (List.nodup_cons.mp hn).2
    have hla : ∀ v ∈ active, x < v := fun v hv => ha v (by simp [hv])
    cases active with
    | nil =>
      have hvalid' : ¬ ZhaoTableFour.forbidden (u :: (guards ++ [b])) := by simpa using hvalid
      have he := zhao_single_larger_pop_iff hu hg hvalid'
      have hgvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b]) := by simpa using hs
      have hpush := guard_push_eq hg hgvalid
      by_cases hf : ZhaoTableFour.forbidden (x :: u :: (guards ++ [b]))
      · have ht := he.mp hf
        simp [ZhaoTableFour.push, hf, hpush, ht]
      · have ht : ¬ ((x < b ∧ b < u) ∨ (guards = [] ∧ u < b)) := fun h => hf (he.mpr h)
        change (ZhaoTableFour.push x (u :: (guards ++ [b])) = ([u], x :: (guards ++ [b]))) ↔ _
        rw [ZhaoTableFour.push, ite_eq_right hf]
        constructor
        · intro heq
          have := congrArg Prod.fst heq
          simp at this
        · intro h
          exact (ht (h u rfl)).elim
    | cons v active =>
      have hv := hla v (by simp)
      have huv : u ≠ v := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
      have hp := pop_two_larger hu hv huv (tail := active ++ guards ++ [b])
      have ih' := ih htail hla hs
      rw [show (u :: v :: active) ++ guards ++ [b] =
        u :: v :: (active ++ guards ++ [b]) by rfl]
      rw [ZhaoTableFour.push, ite_eq_left hp, List.getLast?_cons_cons]
      simp only [Prod.mk.injEq, List.cons.injEq, true_and, eq_self]
      rw [← Prod.mk.injEq, Prod.eta]
      exact ih'

theorem zhao_push_respects_guards {x b : ℕ} {active guards : List ℕ}
    (hg : ∀ g ∈ guards, g < x)
    (hvalid : ¬ ZhaoTableFour.forbidden (active ++ guards ++ [b])) :
    ∃ left : List ℕ, active = (ZhaoTableFour.push x (active ++ guards ++ [b])).1 ++ left ∧
      (ZhaoTableFour.push x (active ++ guards ++ [b])).2 = (x :: left) ++ guards ++ [b] := by
  induction active with
  | nil =>
    have h : ¬ ZhaoTableFour.forbidden (guards ++ [b]) := by simpa using hvalid
    exact ⟨[], by simp [guard_push_eq hg h], by simp [guard_push_eq hg h]⟩
  | cons u active ih =>
    change ¬ ZhaoTableFour.forbidden (u :: (active ++ guards ++ [b])) at hvalid
    have hs : ¬ ZhaoTableFour.forbidden (active ++ guards ++ [b]) :=
      fun h => hvalid (zhao_forbidden_cons_of_forbidden u h)
    by_cases hp : ZhaoTableFour.forbidden (x :: u :: (active ++ guards ++ [b]))
    · obtain ⟨left, h₁, h₂⟩ := ih hs
      refine ⟨left, ?_, ?_⟩
      · change u :: active = (ZhaoTableFour.push x (u :: (active ++ guards ++ [b]))).1 ++ left
        rw [ZhaoTableFour.push, ite_eq_left hp]
        exact congrArg (List.cons u) h₁
      · change (ZhaoTableFour.push x (u :: (active ++ guards ++ [b]))).2 =
          (x :: left) ++ guards ++ [b]
        rwa [ZhaoTableFour.push, ite_eq_left hp]
    · refine ⟨u :: active, ?_, ?_⟩
      · change u :: active = (ZhaoTableFour.push x (u :: (active ++ guards ++ [b]))).1 ++ (u :: active)
        rw [ZhaoTableFour.push, ite_eq_right hp]
        rfl
      · change (ZhaoTableFour.push x (u :: (active ++ guards ++ [b]))).2 =
          (x :: u :: active) ++ guards ++ [b]
        rw [ZhaoTableFour.push, ite_eq_right hp]
        rfl

-- Splitting at the minimum separates the larger and smaller active letters.

private theorem trace_valid (input stack : List ℕ) (hs : ¬ ZhaoTableFour.forbidden stack) :
    ¬ ZhaoTableFour.forbidden (zhaoStackTrace input stack).2 := by
  induction input generalizing stack with
  | nil => exact hs
  | cons u input ih => exact ih _ (zhao_push_preserves_valid_stack hs)

theorem zhao_trace_partition {input active guards : List ℕ} {b : ℕ}
    (hg : ∀ x ∈ input, ∀ g ∈ guards, g < x)
    (hvalid : ¬ ZhaoTableFour.forbidden (active ++ guards ++ [b])) :
    ∃ left : List ℕ,
      (zhaoStackTrace input (active ++ guards ++ [b])).2 = left ++ guards ++ [b] ∧
      ((zhaoStackTrace input (active ++ guards ++ [b])).1 ++ left).Perm (input ++ active) ∧
      (input ≠ [] → left ≠ []) := by
  induction input generalizing active with
  | nil => exact ⟨active, rfl, .refl _, fun h => (h rfl).elim⟩
  | cons x input ih =>
    let p := (ZhaoTableFour.push x (active ++ guards ++ [b])).1
    obtain ⟨rest, hact, hpush⟩ := zhao_push_respects_guards (hg x (by simp)) hvalid
    have hs : ¬ ZhaoTableFour.forbidden ((x :: rest) ++ guards ++ [b]) := by
      rw [← hpush]
      exact zhao_push_preserves_valid_stack hvalid
    obtain ⟨left, hleft, hper, hne⟩ := ih (fun y hy => hg y (by simp [hy])) hs
    refine ⟨left, ?_, ?_, ?_⟩
    · simpa only [zhaoStackTrace, hpush] using hleft
    · change (p ++ (zhaoStackTrace input _).1 ++ left).Perm ((x :: input) ++ active)
      rw [hpush, List.append_assoc]
      refine (hper.append_left p).trans ?_
      have h₁ : (p ++ (input ++ x :: rest)).Perm (x :: (p ++ (input ++ rest))) := by
        simpa only [List.append_assoc] using
          (List.perm_cons_append_cons (l₁ := p ++ input) (l₂ := rest) x (.refl _)).symm
      have h₂ : (x :: (p ++ (input ++ rest))).Perm ((x :: input) ++ (p ++ rest)) := by
        apply List.Perm.cons
        change (p ++ (input ++ rest)).Perm (input ++ (p ++ rest))
        simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := p) (l₂ := input)).append_right rest
      exact (h₁.trans h₂).trans (by rw [← hact])
    · intro _
      cases input with
      | nil =>
        change (x :: rest) ++ guards ++ [b] = left ++ guards ++ [b] at hleft
        have he : x :: rest = left := List.append_cancel_right (List.append_cancel_right hleft)
        rw [← he]
        exact List.cons_ne_nil _ _
      | cons y input => exact hne (List.cons_ne_nil _ _)

theorem zhao_minimum_split {pre post guards : List ℕ} {x b : ℕ}
    (hpre : ∀ u ∈ pre, x < u) (hg : ∀ g ∈ guards, g < x)
    (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b]))
    (hdesc : ∀ i, i + 2 < (ZhaoTableFour.process (pre ++ x :: post) (guards ++ [b])).length →
      (ZhaoTableFour.process (pre ++ x :: post) (guards ++ [b]))[i+1]! <
        (ZhaoTableFour.process (pre ++ x :: post) (guards ++ [b]))[i]!) :
    ∃ drained : List ℕ,
      (zhaoStackTrace pre (guards ++ [b])).2 = drained ++ guards ++ [b] ∧
      ((zhaoStackTrace pre (guards ++ [b])).1 ++ drained).Perm pre ∧
      ZhaoTableFour.push x (zhaoStackTrace pre (guards ++ [b])).2 =
        (drained, (x :: guards) ++ [b]) := by
  have stackGuard : ¬ ZhaoTableFour.forbidden ([] ++ guards ++ [b]) := by simpa using hvalid
  obtain ⟨drained, hdrained, hperm, _⟩ := zhao_trace_partition
    (input := pre) (active := []) (b := b) (fun u hu g hg' => (hg g hg').trans (hpre u hu))
    stackGuard
  simp only [List.nil_append, List.append_nil] at hdrained hperm
  have hdvalid : ¬ ZhaoTableFour.forbidden (drained ++ guards ++ [b]) := by
    rw [← hdrained]
    exact trace_valid pre _ hvalid
  obtain ⟨save, hparts, hnew⟩ := zhao_push_respects_guards hg hdvalid
  have hsave : save = [] := by
    cases save with
    | nil => rfl
    | cons u save =>
      exfalso
      have hu : u ∈ drained := by rw [hparts]; simp
      have hu' : u ∈ pre := hperm.mem_iff.mp (List.mem_append_right _ hu)
      have sub : [x, u, b].Sublist (((x :: u :: save) ++ guards) ++ [b]) := by
        have h₂ : [x,u].Sublist (x :: u :: save) :=
          (List.nil_sublist save).cons_cons u |>.cons_cons x
        exact (h₂.append (List.nil_sublist guards)).append (.refl [b])
      have hstack : [x, u, b].Sublist
          (ZhaoTableFour.push x (zhaoStackTrace pre (guards ++ [b])).2).2 := by
        rwa [hdrained, hnew]
      exact (zhao_remaining_active_must_precede_minimum hdesc hstack).not_gt (hpre _ hu')
  refine ⟨drained, hdrained, hperm, ?_⟩
  rw [hdrained]
  subst save
  simp only [List.append_nil] at hparts
  exact Prod.ext hparts.symm hnew

def zhaoSortedActive (word guards : List ℕ) (b : ℕ) : Prop :=
  (ZhaoTableFour.process word (guards ++ [b])).dropLast.Pairwise (· > ·)

theorem zhao_sorted_split_of_flush {pre post guards drained : List ℕ} {x b : ℕ}
    (hpre : ∀ u ∈ pre, x < u) (hpost : ∀ u ∈ post, x < u) (hg : ∀ g ∈ guards, g < x)
    (hguard : guards.Pairwise (· > ·)) (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b]))
    (hdrained : (zhaoStackTrace pre (guards ++ [b])).2 = drained ++ guards ++ [b])
    (hperm : ((zhaoStackTrace pre (guards ++ [b])).1 ++ drained).Perm pre)
    (hflush : ZhaoTableFour.push x (zhaoStackTrace pre (guards ++ [b])).2 =
      (drained, (x :: guards) ++ [b])) :
    zhaoSortedActive (pre ++ x :: post) guards b ↔
      zhaoSortedActive pre guards b ∧ zhaoSortedActive post (x :: guards) b ∧
        ∀ u ∈ pre, ∀ v ∈ post, v < u := by
  let marked := x :: guards
  have marked_valid : ¬ ZhaoTableFour.forbidden (marked ++ [b]) := by
    have ht := zhao_push_preserves_valid_stack (x := x) (trace_valid pre _ hvalid)
    rw [hflush] at ht
    exact ht
  have hpGuard (u : ℕ) (hu : u ∈ post) (g : ℕ) (hgm : g ∈ marked) : g < u := by
    rcases List.mem_cons.mp hgm with he | he
    · simpa only [he] using hpost u hu
    · exact (hg g he).trans (hpost u hu)
  obtain ⟨left, hleft, hpostperm, _⟩ := zhao_trace_partition (input := post) (active := [])
    (b := b) hpGuard (by simpa using marked_valid)
  simp only [List.nil_append, List.append_nil] at hleft hpostperm
  let first := (zhaoStackTrace pre (guards ++ [b])).1 ++ drained
  let second := (zhaoStackTrace post (marked ++ [b])).1 ++ left
  have hresult : ZhaoTableFour.process (pre ++ x :: post) (guards ++ [b]) =
      (first ++ second ++ marked) ++ [b] := by
    rw [zhao_process_append]
    simp only [ZhaoTableFour.process, hflush]
    change (zhaoStackTrace pre (guards ++ [b])).1 ++
      (drained ++ ZhaoTableFour.process post (marked ++ [b])) = _
    rw [zhao_stackTrace_process post (marked ++ [b]), hleft]
    simp only [first, second, List.append_assoc]
  have hpre_out : (ZhaoTableFour.process pre (guards ++ [b])).dropLast = first ++ guards := by
    rw [zhao_stackTrace_process, hdrained]
    simp [first, ← List.append_assoc]
  have hpost_out : (ZhaoTableFour.process post (marked ++ [b])).dropLast = second ++ marked := by
    rw [zhao_stackTrace_process, hleft]
    simp [second, ← List.append_assoc]
  have markedOrdered : marked.Pairwise (· > ·) := List.pairwise_cons.mpr ⟨hg, hguard⟩
  have firstGuard (u : ℕ) (hu : u ∈ first) (g : ℕ) (hgm : g ∈ marked) : g < u := by
    have hbefore := hpre u (hperm.mem_iff.mp hu)
    rcases List.mem_cons.mp hgm with he | he
    · simpa only [he] using hbefore
    · exact (hg g he).trans hbefore
  have secondGuard (v : ℕ) (hv : v ∈ second) (g : ℕ) (hgm : g ∈ marked) : g < v :=
    hpGuard v (hpostperm.mem_iff.mp hv) g hgm
  unfold zhaoSortedActive
  have full : (ZhaoTableFour.process (pre ++ x :: post) (guards ++ [b])).dropLast =
      first ++ second ++ marked := by simp [hresult]
  change _ ↔ _ ∧ (ZhaoTableFour.process post (marked ++ [b])).dropLast.Pairwise (· > ·) ∧ _
  rw [full, hpre_out, hpost_out]
  simp only [List.pairwise_append, hguard, markedOrdered, true_and]
  constructor
  · rintro ⟨⟨hfirst, hsecond, hsep⟩, _⟩
    refine ⟨⟨hfirst, fun u hu g hg' => firstGuard u hu g (List.mem_cons_of_mem _ hg')⟩,
      ⟨hsecond, secondGuard⟩, ?_⟩
    intro u hu v hv
    exact hsep u (hperm.mem_iff.mpr hu) v (hpostperm.mem_iff.mpr hv)
  · rintro ⟨⟨hfirst, _⟩, ⟨hsecond, _⟩, hsep⟩
    refine ⟨⟨hfirst, hsecond, fun u hu v hv => hsep u (hperm.mem_iff.mp hu) v (hpostperm.mem_iff.mp hv)⟩, ?_⟩
    intro u hu g hg'
    exact (List.mem_append.mp hu).elim
      (fun hu => firstGuard u hu g hg') (fun hu => secondGuard u hu g hg')

private theorem sorted_pre_flush_criterion {pre guards drained : List ℕ} {x b : ℕ}
    (hpre : ∀ u ∈ pre, x < u) (hb : b ∉ pre) (hn : pre.Nodup)
    (hg : ∀ g ∈ guards, g < x) (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b]))
    (hsorted : zhaoSortedActive pre guards b)
    (hdrained : (zhaoStackTrace pre (guards ++ [b])).2 = drained ++ guards ++ [b])
    (hperm : ((zhaoStackTrace pre (guards ++ [b])).1 ++ drained).Perm pre)
    (hne : pre ≠ [] → drained ≠ []) :
    ZhaoTableFour.push x (zhaoStackTrace pre (guards ++ [b])).2 =
      (drained, (x :: guards) ++ [b]) ↔
      pre = [] ∨ (x < b ∧ (guards = [] ∨ ∀ u ∈ pre, b < u)) := by
  let early := (zhaoStackTrace pre (guards ++ [b])).1
  have hdvalid : ¬ ZhaoTableFour.forbidden (drained ++ guards ++ [b]) := by
    rw [← hdrained]
    exact trace_valid pre _ hvalid
  have drainedNodup : drained.Nodup :=
    (hperm.nodup_iff.mpr hn).sublist (List.sublist_append_right early drained)
  have drainedMem (u : ℕ) (hu : u ∈ drained) : u ∈ pre :=
    hperm.mem_iff.mp (List.mem_append_right early hu)
  have hdesc : (early ++ drained).Pairwise (· > ·) := by
    unfold zhaoSortedActive at hsorted
    rw [zhao_stackTrace_process, hdrained] at hsorted
    change (early ++ (drained ++ guards ++ [b])).dropLast.Pairwise (· > ·) at hsorted
    rw [← List.append_assoc, ← List.append_assoc] at hsorted
    simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil] at hsorted
    exact (List.pairwise_append.mp hsorted).1
  rw [hdrained]
  change (ZhaoTableFour.push x (drained ++ guards ++ [b]) = (drained, x :: (guards ++ [b]))) ↔ _
  rw [zhao_minimum_flush_iff drainedNodup (fun u hu => hpre u (drainedMem u hu)) hg hdvalid]
  by_cases he : pre = []
  · have hzero : drained = [] := by
      have htt := hperm.length_eq
      rw [he, List.length_nil, List.length_append] at htt
      exact List.length_eq_zero_iff.mp (by omega)
    simp [hzero, he]
  · rw [or_iff_right he]
    let last := drained.getLast (hne he)
    have hlast : drained.getLast? = some last := List.getLast?_eq_some_getLast (hne he)
    have memLast : last ∈ pre := drainedMem _ (List.getLast_mem (hne he))
    have leLast (v : ℕ) (hv : v ∈ pre) : last ≤ v := by
      have hv' : v ∈ early ++ drained := hperm.mem_iff.mpr hv
      have hrel := (hdesc.imp (fun h => Nat.le_of_lt h) :
        (early ++ drained).Pairwise (· ≥ ·)).rel_getLast hv'
      rwa [List.getLast_append_right (hne he)] at hrel
    constructor
    · intro hf
      rcases hf last hlast with ⟨hx, hl⟩ | ⟨hno, hl⟩
      · exact ⟨hx, Or.inr (fun u hu => hl.trans_le (leLast _ hu))⟩
      · exact ⟨(hpre _ memLast).trans hl, Or.inl hno⟩
    · rintro ⟨hx, hno | hall⟩ u hu
      · have heq : u = last := Option.some.inj (hu.symm.trans hlast)
        subst u
        have hne' : b ≠ last := fun h => hb (h.symm ▸ memLast)
        exact (lt_or_gt_of_ne hne').elim (fun h => Or.inl ⟨hx,h⟩)
          (fun h => Or.inr ⟨hno,h⟩)
      · have heq : u = last := Option.some.inj (hu.symm.trans hlast)
        subst u
        exact Or.inl ⟨hx, hall last memLast⟩

theorem zhao_sorted_minimum_iff {pre post guards : List ℕ} {x b : ℕ}
    (hpre : ∀ u ∈ pre, x < u) (hpost : ∀ u ∈ post, x < u) (hbot : b ∉ pre) (hn : pre.Nodup)
    (hg : ∀ g ∈ guards, g < x) (hguard : guards.Pairwise (· > ·))
    (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b])) :
    zhaoSortedActive (pre ++ x :: post) guards b ↔
      zhaoSortedActive pre guards b ∧ zhaoSortedActive post (x :: guards) b ∧
        (∀ u ∈ pre, ∀ v ∈ post, v < u) ∧
        (pre = [] ∨ (x < b ∧ (guards = [] ∨ ∀ u ∈ pre, b < u))) := by
  obtain ⟨drained, hleft, hperm, hne⟩ := zhao_trace_partition
    (input := pre) (active := []) (b := b) (fun u hu g hg' => (hg g hg').trans (hpre u hu))
    (by simpa using hvalid)
  simp only [List.nil_append, List.append_nil] at hleft hperm
  have cut := zhao_sorted_split_of_flush hpre hpost hg hguard hvalid hleft hperm
  have criterion := fun hsorted => sorted_pre_flush_criterion hpre hbot hn hg hvalid hsorted hleft hperm hne
  constructor
  · intro hs
    have hdesc := (zhao_desc_iff_pairwise_dropLast _).mpr hs
    obtain ⟨left, hleft', _, hflush⟩ := zhao_minimum_split hpre hg hvalid hdesc
    have he : left = drained :=
      List.append_cancel_right (List.append_cancel_right (hleft'.symm.trans hleft))
    subst left
    obtain ⟨hpre', hpost', hsep⟩ := (cut hflush).mp hs
    exact ⟨hpre', hpost', hsep, (criterion hpre').mp hflush⟩
  · rintro ⟨hpre', hpost', hsep, hgate⟩
    exact (cut ((criterion hpre').mpr hgate)).mpr ⟨hpre', hpost', hsep⟩

-- Pascal’s identity evaluates the two counting recurrences.

open scoped BigOperators

private def binomialPrefix (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), (n.choose i : ℤ)

private theorem binomialPrefix_zero (n : ℕ) : binomialPrefix n 0 = 1 := by
  simp [binomialPrefix]

private theorem binomialPrefix_step (n k : ℕ) :
    binomialPrefix (n + 1) (k + 1) = 2 * binomialPrefix n k + n.choose (k + 1) := by
  unfold binomialPrefix
  rw [Finset.sum_range_succ' (f := fun i => ((n + 1).choose i : ℤ))]
  simp_rw [Nat.choose_succ_succ', Int.natCast_add, Finset.sum_add_distrib, Nat.choose_zero_right,
    Int.natCast_one]
  have h := Finset.sum_range_succ' (f := fun i => (n.choose i : ℤ)) (k + 1)
  rw [Finset.sum_range_succ (f := fun i => (n.choose i : ℤ))] at h
  simp only [Nat.choose_zero_right, Int.natCast_one] at h
  linarith only [h]

def zhaoUnguardedCount (high low : ℕ) : ℤ :=
  if low = 0 then 1 else binomialPrefix (high + low) low - (2 : ℤ) ^ (low - 1)

theorem zhaoUnguardedCount_zero (high : ℕ) : zhaoUnguardedCount high 0 = 1 := by
  simp [zhaoUnguardedCount]

private theorem unguarded_one (high : ℕ) :
    zhaoUnguardedCount high 1 = (high + 1).choose 1 := by
  simp [zhaoUnguardedCount, binomialPrefix, Finset.sum_range_succ]

private theorem unguarded_step (high low : ℕ) (h : 0 < low) :
    zhaoUnguardedCount high (low + 1) =
      2 * zhaoUnguardedCount high low + (high + low).choose (low + 1) := by
  simp only [zhaoUnguardedCount, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    h.ne', Nat.add_sub_cancel, ← Nat.add_assoc, binomialPrefix_step]
  have hp : (2 : ℤ)^low = 2^(low - 1) * 2 := by
    rw [← pow_succ, show low - 1 + 1 = low by omega]
  rw [hp]
  ring

theorem zhao_unguarded_recurrence (high low : ℕ) :
    zhaoUnguardedCount high (low + 1) =
      ((high + low + 1).choose (low + 1) : ℤ) +
        ∑ j ∈ Finset.range low, zhaoUnguardedCount high (j + 1) := by
  induction low with
  | zero => simpa using unguarded_one high
  | succ low ih =>
    rw [Finset.sum_range_succ]
    rw [unguarded_step high (low + 1) (by omega)]
    have hchoose : ((high + (low + 1) + 1).choose (low + 1 + 1) : ℤ) =
        (high + low + 1).choose (low + 1) + (high + (low + 1)).choose (low + 1 + 1) := by
      rw [Nat.choose_succ_succ', Int.natCast_add, ← Nat.add_assoc]
    linarith only [ih, hchoose]

private theorem choose_total_int (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ)) = (2 : ℤ)^n := by
  exact_mod_cast Nat.sum_range_choose n

private def prefixTotal (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), binomialPrefix n i

private theorem prefixTotal_step (n : ℕ) : prefixTotal (n + 1) = 2 * prefixTotal n + 2^n := by
  unfold prefixTotal
  rw [Finset.sum_range_succ' (f := binomialPrefix (n+1))]
  simp_rw [binomialPrefix_zero, binomialPrefix_step, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h := Finset.sum_range_succ' (f := fun i => (n.choose i : ℤ)) (n + 1)
  simp only [Nat.choose_zero_right, Int.natCast_one] at h
  rw [Finset.sum_range_succ (f := fun i => (n.choose i : ℤ))] at h
  rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1), Int.natCast_zero, add_zero,
    choose_total_int] at h
  linarith only [h]

private theorem prefixTotal_closed (n : ℕ) :
    prefixTotal n = (2 : ℤ)^n + (n : ℤ) * 2^(n - 1) := by
  cases n with
  | zero => simp [prefixTotal, binomialPrefix]
  | succ n =>
    induction n with
    | zero => norm_num [prefixTotal, binomialPrefix, Finset.sum_range_succ]
    | succ n ih =>
      rw [prefixTotal_step, ih]
      simp only [Nat.cast_succ, Nat.succ_sub_one]
      simp only [pow_succ]
      ring

private theorem geometric_two (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ℤ)^i) = 2^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem zhao_unguarded_total (n : ℕ) :
    (∑ l ∈ Finset.range (n + 1), zhaoUnguardedCount (n - l) l) =
      (n : ℤ) * 2^(n - 1) + 1 := by
  rw [Finset.sum_range_succ']
  simp only [zhaoUnguardedCount_zero]
  have hs :
      (∑ l ∈ Finset.range n, zhaoUnguardedCount (n - (l + 1)) (l + 1)) =
        (∑ l ∈ Finset.range n, binomialPrefix n (l+1)) - ∑ l ∈ Finset.range n, (2 : ℤ)^l := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have hpos := Finset.mem_range.mp hl
    rw [zhaoUnguardedCount, ite_eq_right (by omega : l+1 ≠ 0),
      Nat.sub_add_cancel (show l+1 ≤ n by omega), Nat.add_sub_cancel]
  rw [hs, geometric_two]
  have h := Finset.sum_range_succ' (f := binomialPrefix n) n
  rw [binomialPrefix_zero] at h
  change prefixTotal n = _ at h
  rw [prefixTotal_closed] at h
  linarith only [h]

theorem zhao_guarded_sum (high low : ℕ) :
    (∑ r ∈ Finset.range (high + 1), ((high + low - r).choose low : ℤ)) =
      ((high + low + 1).choose (low + 1) : ℤ) := by
  induction high with
  | zero =>
    rw [Finset.sum_range_one]
    simp
  | succ high ih =>
    rw [Finset.sum_range_succ']
    have hs (r : ℕ) : high + 1 + low - (r + 1) = high + low - r := by omega
    simp only [hs, Nat.sub_zero]
    rw [ih, show high + 1 + low = high + low + 1 by omega]
    have hp := congrArg (fun n : ℕ => (n : ℤ))
      (Nat.choose_succ_succ' (high + low + 1) low)
    push_cast at hp
    linarith only [hp]

-- Count the possible splits and sum over the first input letter.

private def descending (word : List ℕ) : List ℕ :=
  word.mergeSort (fun a b => decide (a ≥ b))

private theorem descending_perm (word : List ℕ) : (descending word).Perm word :=
  List.mergeSort_perm _ _

private theorem descending_sorted (word : List ℕ) : (descending word).Pairwise (· ≥ ·) :=
  List.pairwise_mergeSort' _ _

theorem zhao_canonical_cut {pre post canonical : List ℕ}
    (hsorted : canonical.Pairwise (· ≥ ·)) (hw : (pre ++ post).Perm canonical)
    (hsep : ∀ a ∈ pre, ∀ b ∈ post, b < a) :
    pre.Perm (canonical.take pre.length) ∧ post.Perm (canonical.drop pre.length) := by
  have hp := descending_perm pre
  have hs := descending_perm post
  have hper := (hp.append hs).trans hw
  have hd : (descending pre ++ descending post).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    exact ⟨descending_sorted pre, descending_sorted post,
      fun a ha b hb => (hsep a (hp.mem_iff.mp ha) b (hs.mem_iff.mp hb)).le⟩
  have he := hper.eq_of_pairwise' hd hsorted
  have hlen := hp.length_eq
  constructor
  · have h : canonical.take pre.length = descending pre := by
      rw [← he, ← hlen]
      simp
    rw [h]
    exact hp.symm
  · have h : canonical.drop pre.length = descending post := by
      rw [← he, ← hlen]
      simp
    rw [h]
    exact hs.symm

private noncomputable def acceptedPermutations (letters guards : List ℕ) (b : ℕ) :
    Finset (List ℕ) := by
  classical
  exact letters.permutations'.toFinset.filter (fun w => zhaoSortedActive w guards b)

private theorem mem_acceptedPermutations {letters guards w : List ℕ} {b : ℕ} :
    w ∈ acceptedPermutations letters guards b ↔ w.Perm letters ∧ zhaoSortedActive w guards b := by
  classical
  simp [acceptedPermutations, List.mem_permutations']

private theorem split_at_unique {x : ℕ} {pre post pre' post' : List ℕ}
    (hx : x ∉ pre) (hx' : x ∉ pre')
    (he : pre ++ x :: post = pre' ++ x :: post') : pre = pre' ∧ post = post' := by
  induction pre generalizing pre' with
  | nil =>
    cases pre' with
    | nil => simpa using he
    | cons y pre' =>
      have he' := (List.cons.inj he).1
      exact (hx' (by simp [← he'])).elim
  | cons u pre ih =>
    cases pre' with
    | nil =>
      have he' := (List.cons.inj he).1
      exact (hx (by simp [he'])).elim
    | cons v pre' =>
      obtain ⟨eq, htail⟩ := List.cons.inj he
      obtain ⟨eqpre, eqpost⟩ := ih (by simpa using (fun h => hx (List.mem_cons_of_mem _ h)))
        (by simpa using (fun h => hx' (List.mem_cons_of_mem _ h))) htail
      exact ⟨congrArg₂ List.cons eq eqpre, eqpost⟩

private def splitAllowed (letters guards : List ℕ) (x b r : ℕ) : Prop :=
  r = 0 ∨ (x < b ∧ (guards = [] ∨ ∀ u ∈ letters.take r, b < u))

private noncomputable def splitChoices (letters guards : List ℕ) (x b r : ℕ) :
    Finset (List ℕ × List ℕ) := by
  classical
  exact if splitAllowed letters guards x b r then
    (acceptedPermutations (letters.take r) guards b).product
      (acceptedPermutations (letters.drop r) (x :: guards) b)
    else ∅

private theorem mem_splitChoices {letters guards : List ℕ} {x b r : ℕ} {ps : List ℕ × List ℕ} :
    ps ∈ splitChoices letters guards x b r ↔
      splitAllowed letters guards x b r ∧
        (ps.1.Perm (letters.take r) ∧ zhaoSortedActive ps.1 guards b) ∧
        (ps.2.Perm (letters.drop r) ∧ zhaoSortedActive ps.2 (x :: guards) b) := by
  classical
  by_cases h : splitAllowed letters guards x b r <;>
    simp [splitChoices, h, mem_acceptedPermutations]

theorem zhao_count_by_minimum (letters guards : List ℕ) (x b : ℕ)
    (hsorted : letters.Pairwise (· > ·)) (hmin : ∀ u ∈ letters, x < u) (hbot : b ∉ letters)
    (hg : ∀ g ∈ guards, g < x) (hguard : guards.Pairwise (· > ·))
    (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b])) :
    (acceptedPermutations (x :: letters) guards b).card =
      ∑ r ∈ Finset.range (letters.length + 1),
        (splitChoices letters guards x b r).card := by
  classical
  rw [← Finset.card_sigma]
  refine (Finset.card_bij (s := (Finset.range (letters.length + 1)).sigma
    (splitChoices letters guards x b))
      (t := acceptedPermutations (x :: letters) guards b)
      (fun ps _ => ps.2.1 ++ x :: ps.2.2) ?_ ?_ ?_).symm
  · rintro ⟨r, pre, post⟩ h
    obtain ⟨hr, hps⟩ := Finset.mem_sigma.mp h
    obtain ⟨hgate, ⟨hp, hpsort⟩, ⟨hq, hqsort⟩⟩ := mem_splitChoices.mp hps
    have hpre (u : ℕ) (hu : u ∈ pre) : u ∈ letters :=
      List.mem_of_mem_take (hp.mem_iff.mp hu)
    have hpost (u : ℕ) (hu : u ∈ post) : u ∈ letters :=
      List.mem_of_mem_drop (hq.mem_iff.mp hu)
    have hsep (u : ℕ) (hu : u ∈ pre) (v : ℕ) (hv : v ∈ post) : v < u :=
      hsorted.rel_of_mem_take_of_mem_drop (hp.mem_iff.mp hu) (hq.mem_iff.mp hv)
    have hprev : pre = [] ↔ r = 0 := by
      have hlen := hp.length_eq
      rw [List.length_take, Nat.min_eq_left (by simpa using hr)] at hlen
      exact ⟨fun he => by simpa [he] using hlen.symm,
        fun he => List.length_eq_zero_iff.mp (hlen.trans he)⟩
    have hflush : pre = [] ∨ (x < b ∧ (guards = [] ∨ ∀ u ∈ pre, b < u)) := by
      rcases hgate with hrz | ⟨hxb, hnone | hall⟩
      · exact Or.inl (hprev.mpr hrz)
      · exact Or.inr ⟨hxb, Or.inl hnone⟩
      · exact Or.inr ⟨hxb, Or.inr (fun u hu => hall u (hp.mem_iff.mp hu))⟩
    have hpnodup : pre.Nodup := hp.nodup_iff.mpr hsorted.nodup.take
    apply mem_acceptedPermutations.mpr
    refine ⟨?_, (zhao_sorted_minimum_iff (fun u hu => hmin u (hpre u hu))
        (fun u hu => hmin u (hpost u hu)) (fun h => hbot (hpre b h)) hpnodup hg hguard hvalid).mpr
        ⟨hpsort, hqsort, hsep, hflush⟩⟩
    have hh : (pre ++ post).Perm letters := by simpa using hp.append hq
    exact (List.perm_cons_append_cons (l₁ := pre) (l₂ := post) x (.refl _)).symm.trans (hh.cons x)
  · rintro ⟨r, pre, post⟩ hr ⟨s, pre', post'⟩ hs eq
    have hp := (mem_splitChoices.mp (Finset.mem_sigma.mp hr).2).2.1.1
    have hp' := (mem_splitChoices.mp (Finset.mem_sigma.mp hs).2).2.1.1
    have no (w : List ℕ) {r : ℕ} (h : w.Perm (letters.take r)) : x ∉ w :=
      fun hx => (hmin x (List.mem_of_mem_take (h.mem_iff.mp hx))).false
    obtain ⟨rfl, rfl⟩ := split_at_unique (no _ hp) (no _ hp') eq
    have hr' : r ≤ letters.length := by simpa using (Finset.mem_sigma.mp hr).1
    have hs' : s ≤ letters.length := by simpa using (Finset.mem_sigma.mp hs).1
    have ha := hp.length_eq
    have hb := hp'.length_eq
    rw [List.length_take, Nat.min_eq_left hr'] at ha
    rw [List.length_take, Nat.min_eq_left hs'] at hb
    have he : r = s := ha.symm.trans hb
    subst s
    rfl
  · intro word hw
    obtain ⟨hperm, hsort⟩ := mem_acceptedPermutations.mp hw
    have hmem : x ∈ word := hperm.mem_iff.mpr (by simp)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
    have hper : (pre ++ post).Perm letters :=
      List.Perm.cons_inv ((List.perm_cons_append_cons (l₁ := pre) (l₂ := post) x (.refl _)).trans hperm)
    have hpre (u : ℕ) (hu : u ∈ pre) : u ∈ letters :=
      hper.mem_iff.mp (List.mem_append_left post hu)
    have hpost (u : ℕ) (hu : u ∈ post) : u ∈ letters :=
      hper.mem_iff.mp (List.mem_append_right pre hu)
    have hpnodup : pre.Nodup := (hper.nodup_iff.mpr hsorted.nodup).sublist (List.sublist_append_left pre post)
    obtain ⟨hps, hqs, hsep, hgate⟩ := (zhao_sorted_minimum_iff
      (fun u hu => hmin u (hpre u hu)) (fun u hu => hmin u (hpost u hu))
      (fun h => hbot (hpre b h)) hpnodup hg hguard hvalid).mp hsort
    obtain ⟨hp, hq⟩ := zhao_canonical_cut (hsorted.imp (fun h => h.le)) hper hsep
    have hr : pre.length < letters.length + 1 := by
      have he := hper.length_eq
      simp only [List.length_append] at he
      omega
    refine ⟨⟨pre.length, pre, post⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hr, ?_⟩, rfl⟩
    apply mem_splitChoices.mpr
    refine ⟨?_, ⟨hp, hps⟩, ⟨hq, hqs⟩⟩
    rcases hgate with hnil | ⟨hxb, hnone | hall⟩
    · exact Or.inl (by simp [hnil])
    · exact Or.inr ⟨hxb, Or.inl hnone⟩
    · exact Or.inr ⟨hxb, Or.inr (fun u hu => hall u (hp.mem_iff.mpr hu))⟩

private noncomputable def countActive (letters guards : List ℕ) (b : ℕ) : ℤ :=
  (acceptedPermutations letters guards b).card

private theorem countActive_perm {ls ls' guards : List ℕ} {b : ℕ} (h : ls.Perm ls') :
    countActive ls guards b = countActive ls' guards b := by
  have hsets : acceptedPermutations ls guards b = acceptedPermutations ls' guards b := by
    ext w
    simp only [mem_acceptedPermutations]
    exact and_congr_left' ⟨fun hw => hw.trans h, fun hw => hw.trans h.symm⟩
  rw [countActive, hsets]
  rfl

private theorem countActive_nil {guards : List ℕ} {b : ℕ} (hg : guards.Pairwise (· > ·)) :
    countActive [] guards b = 1 := by
  classical
  have hs : acceptedPermutations [] guards b = {[]} := by
    ext w
    constructor
    · intro hw
      have hp := (mem_acceptedPermutations.mp hw).1
      simpa using hp
    · intro hw
      rw [Finset.mem_singleton] at hw
      subst w
      apply mem_acceptedPermutations.mpr
      exact ⟨.refl _, by simpa [zhaoSortedActive, ZhaoTableFour.process] using hg⟩
  simp [countActive, hs]

private local instance (letters guards : List ℕ) (x b r : ℕ) :
    Decidable (splitAllowed letters guards x b r) := by
  unfold splitAllowed
  infer_instance

private theorem countActive_cut (letters guards : List ℕ) (x b : ℕ)
    (hsorted : letters.Pairwise (· > ·)) (hmin : ∀ u ∈ letters, x < u) (hbot : b ∉ letters)
    (hg : ∀ g ∈ guards, g < x) (hguard : guards.Pairwise (· > ·))
    (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b])) :
    countActive (x :: letters) guards b =
      ∑ r ∈ Finset.range (letters.length + 1),
        if splitAllowed letters guards x b r then
          countActive (letters.take r) guards b * countActive (letters.drop r) (x :: guards) b
        else 0 := by
  classical
  rw [countActive, zhao_count_by_minimum letters guards x b hsorted hmin hbot hg hguard hvalid]
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  by_cases hs : splitAllowed letters guards x b r <;>
    simp [splitChoices, hs, countActive]

private theorem gate_iff_cut_in_high {high low guards : List ℕ} {x b r : ℕ}
    (hx : x < b) (hh : ∀ u ∈ high, b < u) (hl : ∀ u ∈ low, u < b)
    (hr : r ≤ (high ++ low).length) :
    splitAllowed (high ++ low) guards x b r ↔ r ≤ high.length ∨ guards = [] := by
  unfold splitAllowed
  by_cases hi : r ≤ high.length
  · have htake (u : ℕ) (hu : u ∈ (high ++ low).take r) : b < u := by
      rw [List.take_append_of_le_length hi] at hu
      exact hh u (List.mem_of_mem_take hu)
    exact iff_of_true (Or.inr ⟨hx, Or.inr htake⟩) (Or.inl hi)
  · have htake : ¬ ∀ u ∈ (high ++ low).take r, b < u := by
      intro hg
      have hnonempty : (low.take (r - high.length)) ≠ [] := by
        intro hn
        have hlen := congrArg List.length hn
        simp only [List.length_take, List.length_nil] at hlen
        simp only [List.length_append] at hr
        omega
      let u := (low.take (r - high.length)).head hnonempty
      have hu : u ∈ low.take (r - high.length) := List.head_mem hnonempty
      have hu' : u ∈ (high ++ low).take r := by
        rw [List.take_append]
        exact List.mem_append_right _ hu
      exact (hl u (List.mem_of_mem_take hu)).not_gt (hg u hu')
    have hzero : r ≠ 0 := by omega
    simp [hi, hx, hzero, htake]

private theorem countActive_above (letters guards : List ℕ) (b : ℕ)
    (hsorted : letters.Pairwise (· > ·)) (habove : ∀ u ∈ letters, b < u)
    (hsmall : ∀ u ∈ letters, ∀ g ∈ guards, g < u) (hguard : guards.Pairwise (· > ·))
    (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b])) :
    countActive letters guards b = 1 := by
  induction letters using List.reverseRecOn generalizing guards with
  | nil => exact countActive_nil hguard
  | append_singleton rest x ih =>
    obtain ⟨hs, _, hlt⟩ := List.pairwise_append.mp hsorted
    have hx := habove x (by simp)
    have hmin (u : ℕ) (hu : u ∈ rest) : x < u := hlt u hu x (by simp)
    have hbot : b ∉ rest := fun h => (habove b (List.mem_append_left [x] h)).false
    have hg : ∀ g ∈ guards, g < x := hsmall x (by simp)
    have hnew : (x :: guards).Pairwise (· > ·) := List.pairwise_cons.mpr ⟨hg, hguard⟩
    have hnewvalid : ¬ ZhaoTableFour.forbidden ((x :: guards) ++ [b]) :=
      zhao_guard_only_push_allowed hg hvalid
    have hsmall' (u : ℕ) (hu : u ∈ rest) (g : ℕ) (hm : g ∈ x :: guards) : g < u := by
      rcases List.mem_cons.mp hm with rfl | h
      · exact hmin _ hu
      · exact (hg _ h).trans (hmin _ hu)
    have hrec := ih (x :: guards) hs (fun u hu => habove u (List.mem_append_left [x] hu))
      hsmall' hnew hnewvalid
    rw [countActive_perm (List.perm_cons_append_cons (l₁ := rest) (l₂ := []) x
      (by simp : rest.Perm (rest ++ []))).symm,
      countActive_cut rest guards x b hs hmin hbot hg hguard hvalid]
    rw [Finset.sum_eq_single (0 : ℕ)]
    · simp [splitAllowed, countActive_nil hguard, hrec]
    · intro r _ hr
      have hno : ¬ splitAllowed rest guards x b r := by
        simp [splitAllowed, hr, hx.not_gt]
      exact ite_eq_right hno
    · simp

private theorem guarded_count_from_sum {high low guards : List ℕ} {x b : ℕ}
    (hng : guards ≠ []) (hx : x < b) (hh : ∀ u ∈ high, b < u)
    (hl : ∀ u ∈ low, u < b)
    (hterm : ∀ r ≤ high.length,
      countActive ((high ++ low).take r) guards b *
        countActive ((high ++ low).drop r) (x :: guards) b =
        ((high.length + low.length - r).choose low.length : ℤ)) :
    (∑ r ∈ Finset.range ((high ++ low).length + 1),
      if splitAllowed (high ++ low) guards x b r then
        countActive ((high ++ low).take r) guards b *
          countActive ((high ++ low).drop r) (x :: guards) b else 0)
        = ((high.length + low.length + 1).choose (low.length + 1) : ℤ) := by
  have hs : (Finset.range ((high ++ low).length + 1)).filter (fun r => r ≤ high.length) =
      Finset.range (high.length + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, List.length_append]
    omega
  rw [← zhao_guarded_sum high.length low.length, ← hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  have hra := Finset.mem_range.mp hr
  have heq := gate_iff_cut_in_high (guards := guards) hx hh hl (Nat.le_of_lt_succ hra)
  by_cases hrh : r ≤ high.length
  · rw [ite_eq_left (heq.mpr (Or.inl hrh)), hterm r hrh, ite_eq_left hrh]
  · rw [ite_eq_right (fun h => (heq.mp h).elim hrh hng), ite_eq_right hrh]

private theorem countActive_guarded (high low guards : List ℕ) (b : ℕ)
    (hsorted : (high ++ low).Pairwise (· > ·))
    (hh : ∀ u ∈ high, b < u) (hl : ∀ u ∈ low, u < b)
    (hg : ∀ u ∈ high ++ low, ∀ g ∈ guards, g < u)
    (hguard : guards.Pairwise (· > ·))
    (hvalid : ¬ ZhaoTableFour.forbidden (guards ++ [b])) (hng : guards ≠ []) :
    countActive (high ++ low) guards b = ((high.length + low.length).choose low.length : ℤ) := by
  induction low using List.reverseRecOn generalizing high guards with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.append_nil, Nat.choose_zero_right, Int.natCast_one] at *
    exact countActive_above high guards b hsorted hh hg hguard hvalid
  | append_singleton low x ih =>
    rw [← List.append_assoc] at hsorted
    obtain ⟨hs, _, hlt⟩ := List.pairwise_append.mp hsorted
    have hx : x < b := hl x (by simp)
    have hmin (u : ℕ) (hu : u ∈ high ++ low) : x < u := hlt u hu x (by simp)
    have hbot : b ∉ high ++ low := by
      intro hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hh b hb).false
      · exact (hl b (List.mem_append_left [x] hb)).false
    have hlow (u : ℕ) (hu : u ∈ low) : u < b := hl u (List.mem_append_left [x] hu)
    have hgx : ∀ g ∈ guards, g < x := hg x (by simp)
    have hmarkedValid : ¬ ZhaoTableFour.forbidden ((x :: guards) ++ [b]) :=
      zhao_guard_only_push_allowed hgx hvalid
    have hmarkedOrdered : (x :: guards).Pairwise (· > ·) :=
      List.pairwise_cons.mpr ⟨hgx, hguard⟩
    have hmarked_lt (u : ℕ) (hu : u ∈ high ++ low) (g : ℕ) (hgm : g ∈ x :: guards) : g < u := by
      rcases List.mem_cons.mp hgm with rfl | hgm
      · exact hmin u hu
      · exact (hgx _ hgm).trans (hmin u hu)
    rw [← List.append_assoc,
      countActive_perm (List.perm_cons_append_cons (l₁ := high ++ low) (l₂ := []) x
        (by simp : (high ++ low).Perm ((high ++ low) ++ []))).symm,
      countActive_cut (high ++ low) guards x b hs hmin hbot hgx hguard hvalid]
    rw [show (low ++ [x]).length = low.length + 1 by simp, ← Nat.add_assoc]
    apply guarded_count_from_sum hng hx hh hlow
    intro r hr
    rw [List.take_append_of_le_length hr, List.drop_append_of_le_length hr]
    have hhigh := (List.pairwise_append.mp hs).1
    have hfirst := countActive_above (high.take r) guards b hhigh.take
      (fun u hu => hh u (List.mem_of_mem_take hu))
      (fun u hu => hg u (List.mem_append_left _ (List.mem_of_mem_take hu))) hguard hvalid
    have hsecond : ((high.drop r) ++ low).Pairwise (· > ·) := by
      rw [← List.drop_append_of_le_length hr]
      exact hs.drop
    rw [hfirst, one_mul, ih (high.drop r) (x :: guards) hsecond
      (fun u hu => hh u (List.mem_of_mem_drop hu)) hlow
      (fun u hu => hmarked_lt u (by
        rw [← List.drop_append_of_le_length hr] at hu
        exact List.mem_of_mem_drop hu))
      hmarkedOrdered hmarkedValid (List.cons_ne_nil _ _)]
    rw [List.length_drop, show high.length - r + low.length = high.length + low.length - r by omega]

private theorem singleton_valid (b : ℕ) : ¬ ZhaoTableFour.forbidden [b] := by
  rintro (⟨i, j, hij, hj, _, _⟩ | ⟨i, k, hi, _, _⟩)
  · have ht := j.isLt
    simp only [List.length_singleton] at ht hj
    omega
  · have ht := k.isLt
    simp only [List.length_singleton] at ht
    omega

private theorem countActive_unguarded (high low : List ℕ) (b : ℕ)
    (hsorted : (high ++ low).Pairwise (· > ·))
    (hh : ∀ u ∈ high, b < u) (hl : ∀ u ∈ low, u < b) :
    countActive (high ++ low) [] b = zhaoUnguardedCount high.length low.length := by
  generalize hlen : low.length = n
  induction n using Nat.strong_induction_on generalizing high low with
  | h n ih =>
    subst n
    cases low using List.reverseRecOn with
    | nil =>
      simp only [List.append_nil, List.length_nil, zhaoUnguardedCount_zero]
      exact countActive_above high [] b (by simpa using hsorted) hh (by simp) (by simp)
        (singleton_valid b)
    | append_singleton low x =>
      rw [← List.append_assoc] at hsorted
      obtain ⟨hs, _, hlt⟩ := List.pairwise_append.mp hsorted
      have hx : x < b := hl x (by simp)
      have hmin (u : ℕ) (hu : u ∈ high ++ low) : x < u := hlt u hu x (by simp)
      have hbot : b ∉ high ++ low := by
        intro hb
        rcases List.mem_append.mp hb with hb | hb
        · exact (hh b hb).false
        · exact (hl b (List.mem_append_left [x] hb)).false
      have hlow (u : ℕ) (hu : u ∈ low) : u < b := hl u (List.mem_append_left [x] hu)
      have hvalid : ¬ ZhaoTableFour.forbidden ([] ++ [b]) := singleton_valid b
      have hmarkedValid : ¬ ZhaoTableFour.forbidden ((x :: []) ++ [b]) :=
        zhao_guard_only_push_allowed (by simp) hvalid
      have hmarkedOrdered : ([x] : List ℕ).Pairwise (· > ·) := by simp
      have hmarked_lt (u : ℕ) (hu : u ∈ high ++ low) (g : ℕ) (hgm : g ∈ [x]) : g < u := by
        simpa only [List.mem_singleton.mp hgm] using hmin u hu
      rw [← List.append_assoc,
        countActive_perm (List.perm_cons_append_cons (l₁ := high ++ low) (l₂ := []) x
          (by simp : (high ++ low).Perm ((high ++ low) ++ []))).symm,
        countActive_cut (high ++ low) [] x b hs hmin hbot (by simp) (by simp) hvalid]
      simp only [splitAllowed, hx, List.length_append, List.length_singleton, true_and,
        true_or, or_true, ite_true]
      rw [show high.length + low.length + 1 = high.length + 1 + low.length by omega,
        Finset.sum_range_add, zhao_unguarded_recurrence, ← zhao_guarded_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro r hr
        have hrl : r ≤ high.length := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        rw [List.take_append_of_le_length hrl, List.drop_append_of_le_length hrl]
        have hhigh := (List.pairwise_append.mp hs).1
        have hfirst := countActive_above (high.take r) [] b hhigh.take
          (fun u hu => hh u (List.mem_of_mem_take hu)) (by simp) (by simp) hvalid
        have hsecond : ((high.drop r) ++ low).Pairwise (· > ·) := by
          rw [← List.drop_append_of_le_length hrl]
          exact hs.drop
        rw [hfirst, one_mul, countActive_guarded (high.drop r) low [x] b hsecond
          (fun u hu => hh u (List.mem_of_mem_drop hu)) hlow
          (fun u hu => hmarked_lt u (by
            rw [← List.drop_append_of_le_length hrl] at hu
            exact List.mem_of_mem_drop hu))
          hmarkedOrdered hmarkedValid (by simp)]
        rw [List.length_drop, show high.length - r + low.length = high.length + low.length - r by omega]
      · apply Finset.sum_congr rfl
        intro j hj
        have hjl : j + 1 ≤ low.length := Finset.mem_range.mp hj
        rw [show high.length + 1 + j = high.length + (j + 1) by omega,
          List.take_length_add_append, List.drop_length_add_append]
        have hp : (high ++ low.take (j + 1)).Pairwise (· > ·) := by
          rw [← List.take_length_add_append]
          exact hs.take
        have hsuf : (low.drop (j + 1)).Pairwise (· > ·) :=
          (List.pairwise_append.mp hs).2.1.drop
        have hsmall : (low.take (j + 1)).length < (low ++ [x]).length := by
          simp only [List.length_take, List.length_append, List.length_singleton]
          omega
        rw [ih _ hsmall high (low.take (j + 1)) hp hh
          (fun u hu => hlow u (List.mem_of_mem_take hu)) rfl]
        have hlast := countActive_guarded [] (low.drop (j + 1)) [x] b (by simpa using hsuf)
          (by simp) (fun u hu => hlow u (List.mem_of_mem_drop hu))
          (fun u hu => hmarked_lt u (List.mem_append_right _ (List.mem_of_mem_drop (by simpa using hu))))
          hmarkedOrdered hmarkedValid (by simp)
        simp only [List.nil_append, List.length_nil, Nat.zero_add, Nat.choose_self, Int.natCast_one] at hlast
        rw [hlast, mul_one, List.length_take, Nat.min_eq_left hjl]

private def highLetters (n j : ℕ) : List ℕ := (List.range' (j + 2) (n - j)).reverse

private def lowLetters (j : ℕ) : List ℕ := (List.range' 1 j).reverse

private theorem highLetters_gt {n j u : ℕ} (h : u ∈ highLetters n j) : j + 1 < u := by
  simp only [highLetters, List.mem_reverse, List.mem_range'_1] at h
  omega

private theorem lowLetters_lt {j u : ℕ} (h : u ∈ lowLetters j) : u < j + 1 := by
  simp only [lowLetters, List.mem_reverse, List.mem_range'_1] at h
  omega

private theorem letters_sorted (n j : ℕ) :
    (highLetters n j ++ lowLetters j).Pairwise (· > ·) := by
  rw [List.pairwise_append]
  refine ⟨?_, ?_, fun a ha b hb => (lowLetters_lt hb).trans (highLetters_gt ha)⟩
  · exact (List.pairwise_lt_range' (s := j + 2) (n := n - j)).reverse
  · exact (List.pairwise_lt_range' (s := 1) (n := j)).reverse

private theorem range_perm_cut (n j : ℕ) (hj : j ≤ n) :
    ((j + 1) :: highLetters n j ++ lowLetters j).Perm (List.range' 1 (n + 1)) := by
  have hsplit :
      List.range' 1 (n + 1) = List.range' 1 j ++ ((j + 1) :: List.range' (j + 2) (n - j)) := by
    rw [show n + 1 = j + (n - j + 1) by omega, ← List.range'_append_1, List.range'_succ]
    rw [Nat.add_comm 1 j]
  rw [hsplit]
  refine ((List.Perm.append (List.reverse_perm _) (List.reverse_perm _)).cons _).trans ?_
  exact List.perm_cons_append_cons _ List.perm_append_comm

private noncomputable def allSortable (n : ℕ) : Finset (List ℕ) := by
  classical
  exact ((List.range' 1 n).permutations'.toFinset).filter (fun w =>
    ¬ ZhaoTableFour.containsClassical231 (ZhaoTableFour.process w []))

private theorem mem_allSortable {n : ℕ} {w : List ℕ} :
    w ∈ allSortable n ↔ w.Perm (List.range' 1 n) ∧
      ¬ ZhaoTableFour.containsClassical231 (ZhaoTableFour.process w []) := by
  classical
  simp [allSortable, List.mem_permutations']

private theorem target_card_eq (n : ℕ) :
    ZhaoTableFour.sortingClassSize n = (allSortable n).card := by
  have hs : (((List.range' 1 n).permutations').filter fun input =>
      decide (¬ ZhaoTableFour.containsClassical231 (ZhaoTableFour.process input []))).toFinset =
      allSortable n := by
    ext w
    simp [List.mem_permutations', mem_allSortable]
  exact congrArg Finset.card hs

private theorem sort_cons_iff {b : ℕ} {rest : List ℕ} (hn : (b :: rest).Nodup) :
    (¬ ZhaoTableFour.containsClassical231 (ZhaoTableFour.process (b :: rest) [])) ↔
      zhaoSortedActive rest [] b := by
  rw [zhao_sorts_iff_output_descends_until_last hn, zhao_desc_iff_pairwise_dropLast]
  rfl

private theorem card_by_first (n : ℕ) :
    (allSortable (n + 1)).card = ∑ j ∈ Finset.range (n + 1),
      (acceptedPermutations (highLetters n j ++ lowLetters j) [] (j + 1)).card := by
  classical
  rw [← Finset.card_sigma]
  refine (Finset.card_bij
    (s := (Finset.range (n + 1)).sigma (fun j =>
      acceptedPermutations (highLetters n j ++ lowLetters j) [] (j + 1)))
    (t := allSortable (n + 1))
    (fun p _ => (p.1 + 1) :: p.2) ?_ ?_ ?_).symm
  · rintro ⟨j, rest⟩ h
    obtain ⟨hj, hrest⟩ := Finset.mem_sigma.mp h
    obtain ⟨hp, hsort⟩ := mem_acceptedPermutations.mp hrest
    have hperm := (hp.cons (j + 1)).trans (range_perm_cut n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    have hn := hperm.nodup_iff.mpr ((List.pairwise_lt_range' (s := 1) (n := n + 1)).nodup)
    exact mem_allSortable.mpr ⟨hperm, (sort_cons_iff hn).mpr hsort⟩
  · rintro ⟨i, u⟩ _ ⟨j, v⟩ _ he
    obtain ⟨hij, huv⟩ := List.cons.inj he
    change i + 1 = j + 1 at hij
    change u = v at huv
    have heq : i = j := by omega
    subst j
    subst v
    rfl
  · intro word hw
    obtain ⟨hperm, hsort⟩ := mem_allSortable.mp hw
    cases word with
    | nil =>
      have he := hperm.length_eq
      simp at he
    | cons b rest =>
      have hb := List.mem_range'_1.mp (hperm.mem_iff.mp (by simp : b ∈ b :: rest))
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      have hj : j ≤ n := by omega
      have hp := List.Perm.cons_inv (hperm.trans (range_perm_cut n j hj).symm)
      have hn := hperm.nodup_iff.mpr ((List.pairwise_lt_range' (s := 1) (n := n + 1)).nodup)
      refine ⟨⟨j, rest⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show j < n + 1 by omega), ?_⟩, rfl⟩
      exact mem_acceptedPermutations.mpr ⟨hp, (sort_cons_iff hn).mp hsort⟩

private theorem count_formula_succ (n : ℕ) :
    (ZhaoTableFour.sortingClassSize (n + 1) : ℤ) = (n : ℤ) * 2^(n - 1) + 1 := by
  rw [target_card_eq, card_by_first]
  push_cast
  rw [← zhao_unguarded_total n]
  apply Finset.sum_congr rfl
  intro j _
  change countActive (highLetters n j ++ lowLetters j) [] (j + 1) = _
  rw [countActive_unguarded _ _ _ (letters_sorted n j)
    (fun _ => highLetters_gt) (fun _ => lowLetters_lt)]
  simp [highLetters, lowLetters]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := count_formula_succ m
  rw [show m.succ - 1 = m by omega, show m.succ - 2 = m - 1 by omega]
  exact_mod_cast h
