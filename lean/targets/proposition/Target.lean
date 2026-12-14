import Mathlib

def gordonLegal {G : Type*} [DecidableEq G] (advance : G → G → G)
    (current : G) (visited used : Finset G) (step : G) : Prop :=
  step ∉ used ∧ advance current step ∉ visited

def gordonWins {G : Type*} [DecidableEq G] (advance : G → G → G) :
    ℕ → G → Finset G → Finset G → Prop
  | 0, _, _, _ => False
  | fuel + 1, current, visited, used =>
      ∃ step, gordonLegal advance current visited used step ∧
        ¬ gordonWins advance fuel (advance current step)
          (insert (advance current step) visited) (insert step used)

def gordonFirstWins {G : Type*} [Fintype G] [DecidableEq G]
    (advance : G → G → G) (identity : G) : Prop :=
  gordonWins advance (Fintype.card G) identity {identity} ∅

def gordonOpeningWins (n : ℕ) (d : ZMod n) : Prop :=
  d ≠ 0 ∧ ¬ gordonWins (G := ZMod n) (· + ·) (n-1) d {0,d} {d}

def wishpool_target_prop : Prop :=
  (∀ d : ZMod 10, gordonOpeningWins 10 d ↔ d = 5) ∧
  (∀ d : ZMod 12, gordonOpeningWins 12 d ↔ d = 6)
