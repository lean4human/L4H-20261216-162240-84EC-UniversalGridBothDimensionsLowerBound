import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Basic

abbrev Pt45 := EuclideanSpace ℝ (Fin 2)

def Drawing45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Function.Injective p ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u,v) ≠ s(x,y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆
        p '' (({u,v} : Set (Fin n)) ∩ {x,y})

def Strict45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Drawing45 G p ∧ ∀ u v, G.Adj u v → ∀ w, p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v

def planar45 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p, Strict45 G p

def universal45 (n : ℕ) (P : Finset Pt45) : Prop :=
  ∀ G : SimpleGraph (Fin n), planar45 G →
    ∃ p, Strict45 G p ∧ ∀ i, p i ∈ P

def grid45 (w h : ℕ) (P : Finset Pt45) : Prop :=
  ∀ x, x ∈ P ↔ ∃ i : Fin w, ∃ j : Fin h,
    x 0 = (i.val : ℝ) ∧ x 1 = (j.val : ℝ)

def wishpool_target_prop : Prop :=
  ∀ n w h : ℕ, ∀ P : Finset Pt45,
    grid45 w h P → universal45 n P → n ≤ 3*w ∧ n ≤ 3*h