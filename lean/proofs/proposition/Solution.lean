import Target

def gwB {G : Type} [DecidableEq G] (adv : G → G → G) (steps : List G) :
    ℕ → G → Finset G → Finset G → Bool
  | 0, _, _, _ => false
  | f + 1, c, v, u => steps.any (fun s =>
      decide (s ∉ u ∧ adv c s ∉ v) && !gwB adv steps f (adv c s) (insert (adv c s) v) (insert s u))

theorem gwB_iff {G : Type} [DecidableEq G] (adv : G → G → G) (steps : List G)
    (hs : ∀ s, s ∈ steps) :
    ∀ f c v u, gwB adv steps f c v u = true ↔ gordonWins adv f c v u := by
  intro f
  induction f with
  | zero => intro c v u; simp [gwB, gordonWins]
  | succ f ih =>
    intro c v u
    simp only [gwB, gordonWins, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', gordonLegal]
    constructor
    · rintro ⟨s, _, h1, h2⟩
      refine ⟨s, h1, ?_⟩
      rw [← ih]; simp [h2]
    · rintro ⟨s, h1, h2⟩
      refine ⟨s, hs s, h1, ?_⟩
      rw [← ih] at h2; simpa using h2

theorem gwB_false {G : Type} [DecidableEq G] (adv : G → G → G) (steps : List G)
    (hs : ∀ s, s ∈ steps) (f : ℕ) (c : G) (v u : Finset G)
    (h : gwB adv steps f c v u = false) : ¬ gordonWins adv f c v u := by
  rw [← gwB_iff adv steps hs]; simp [h]

def steps10 : List (ZMod 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem hs10 : ∀ s : ZMod 10, s ∈ steps10 := by decide

theorem all10 : ∀ d : ZMod 10, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by decide

theorem w10_1 : gordonWins (G := ZMod 10) (· + ·) (10 - 1) 1 {0, 1} {1} :=
  (gwB_iff _ steps10 hs10 _ _ _ _).mp (by decide +kernel)

theorem w10_2 : gordonWins (G := ZMod 10) (· + ·) (10 - 1) 2 {0, 2} {2} :=
  (gwB_iff _ steps10 hs10 _ _ _ _).mp (by decide +kernel)

theorem w10_3 : gordonWins (G := ZMod 10) (· + ·) (10 - 1) 3 {0, 3} {3} :=
  (gwB_iff _ steps10 hs10 _ _ _ _).mp (by decide +kernel)

theorem w10_4 : gordonWins (G := ZMod 10) (· + ·) (10 - 1) 4 {0, 4} {4} :=
  (gwB_iff _ steps10 hs10 _ _ _ _).mp (by decide +kernel)

theorem w10_5 : ¬ gordonWins (G := ZMod 10) (· + ·) (10 - 1) 5 {0, 5} {5} :=
  gwB_false _ steps10 hs10 _ _ _ _ (by decide +kernel)

theorem w10_6 : gordonWins (G := ZMod 10) (· + ·) (10 - 1) 6 {0, 6} {6} :=
  (gwB_iff _ steps10 hs10 _ _ _ _).mp (by decide +kernel)

theorem w10_7 : gordonWins (G := ZMod 10) (· + ·) (10 - 1) 7 {0, 7} {7} :=
  (gwB_iff _ steps10 hs10 _ _ _ _).mp (by decide +kernel)

theorem w10_8 : gordonWins (G := ZMod 10) (· + ·) (10 - 1) 8 {0, 8} {8} :=
  (gwB_iff _ steps10 hs10 _ _ _ _).mp (by decide +kernel)

theorem w10_9 : gordonWins (G := ZMod 10) (· + ·) (10 - 1) 9 {0, 9} {9} :=
  (gwB_iff _ steps10 hs10 _ _ _ _).mp (by decide +kernel)

theorem part10 : ∀ d : ZMod 10, gordonOpeningWins 10 d ↔ d = 5 := by
  intro d
  unfold gordonOpeningWins
  rcases all10 d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact iff_of_false (fun h => h.1 rfl) (by decide)
  · exact iff_of_false (fun h => h.2 w10_1) (by decide)
  · exact iff_of_false (fun h => h.2 w10_2) (by decide)
  · exact iff_of_false (fun h => h.2 w10_3) (by decide)
  · exact iff_of_false (fun h => h.2 w10_4) (by decide)
  · exact iff_of_true ⟨by decide, w10_5⟩ rfl
  · exact iff_of_false (fun h => h.2 w10_6) (by decide)
  · exact iff_of_false (fun h => h.2 w10_7) (by decide)
  · exact iff_of_false (fun h => h.2 w10_8) (by decide)
  · exact iff_of_false (fun h => h.2 w10_9) (by decide)

def steps12 : List (ZMod 12) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

theorem hs12 : ∀ s : ZMod 12, s ∈ steps12 := by decide

theorem all12 : ∀ d : ZMod 12, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by decide

theorem w12_1 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 1 {0, 1} {1} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_2 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 2 {0, 2} {2} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_3 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 3 {0, 3} {3} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_4 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 4 {0, 4} {4} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_5 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 5 {0, 5} {5} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_6 : ¬ gordonWins (G := ZMod 12) (· + ·) (12 - 1) 6 {0, 6} {6} :=
  gwB_false _ steps12 hs12 _ _ _ _ (by decide +kernel)

theorem w12_7 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 7 {0, 7} {7} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_8 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 8 {0, 8} {8} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_9 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 9 {0, 9} {9} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_10 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 10 {0, 10} {10} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem w12_11 : gordonWins (G := ZMod 12) (· + ·) (12 - 1) 11 {0, 11} {11} :=
  (gwB_iff _ steps12 hs12 _ _ _ _).mp (by decide +kernel)

theorem part12 : ∀ d : ZMod 12, gordonOpeningWins 12 d ↔ d = 6 := by
  intro d
  unfold gordonOpeningWins
  rcases all12 d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact iff_of_false (fun h => h.1 rfl) (by decide)
  · exact iff_of_false (fun h => h.2 w12_1) (by decide)
  · exact iff_of_false (fun h => h.2 w12_2) (by decide)
  · exact iff_of_false (fun h => h.2 w12_3) (by decide)
  · exact iff_of_false (fun h => h.2 w12_4) (by decide)
  · exact iff_of_false (fun h => h.2 w12_5) (by decide)
  · exact iff_of_true ⟨by decide, w12_6⟩ rfl
  · exact iff_of_false (fun h => h.2 w12_7) (by decide)
  · exact iff_of_false (fun h => h.2 w12_8) (by decide)
  · exact iff_of_false (fun h => h.2 w12_9) (by decide)
  · exact iff_of_false (fun h => h.2 w12_10) (by decide)
  · exact iff_of_false (fun h => h.2 w12_11) (by decide)

theorem wishpool_solution : wishpool_target_prop := ⟨part10, part12⟩
