import Canon.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram
import Canon.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram.Sanity


namespace QT.Witnesses.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram

open PointedHeegaardDiagram PointedHeegaardDiagram.AdmissibleSanity
open PointedHeegaardDiagram.Examples

inductive LensSumRegion | U₀ | U₁ | W
  deriving DecidableEq

instance instFintypeLensSumRegion : Fintype LensSumRegion :=
  ⟨{LensSumRegion.U₀, LensSumRegion.U₁, LensSumRegion.W}, fun x => by cases x <;> decide⟩

def lensSumU (i : Fin 2) : LensSumRegion :=
  if i = 0 then .U₀ else .U₁

def lensSumEnds : Fin 2 × Arc2 → Option ((Fin 2 × Pt) × (Fin 2 × Pt))
  | (i, .one) => some ((i, .p), (i, .q))
  | (i, .two) => some ((i, .q), (i, .p))

@[reducible] def lensSumLens : PointedHeegaardDiagram where
  g := 2
  k := 1
  one_le_k := le_rfl
  Point := Fin 2 × Pt
  alphaOf := fun x => x.1
  betaOf := fun x => x.1
  AlphaArc := Fin 2 × Arc2
  BetaArc := Fin 2 × Arc2
  alphaCircle := fun a => a.1
  betaCircle := fun b => b.1
  alphaEnds := lensSumEnds
  betaEnds := lensSumEnds
  Region := LensSumRegion
  alphaLeft := fun | (i, .one) => lensSumU i | (_, .two) => .W
  alphaRight := fun | (_, .one) => .W | (i, .two) => lensSumU i
  betaLeft := fun | (_, .one) => .W | (i, .two) => lensSumU i
  betaRight := fun | (i, .one) => lensSumU i | (_, .two) => .W
  positive := fun _ => true
  corner := fun
    | (i, .p), s, t => if s == t then .W else lensSumU i
    | (i, .q), s, t => if s == t then lensSumU i else .W
  alphaEnds_circle := by decide +kernel
  betaEnds_circle := by decide +kernel
  alpha_tail := forall_existsUnique _ (by decide +kernel)
  alpha_head := forall_existsUnique _ (by decide +kernel)
  beta_tail := forall_existsUnique _ (by decide +kernel)
  beta_head := forall_existsUnique _ (by decide +kernel)
  alphaCircle_surjective := by decide +kernel
  betaCircle_surjective := by decide +kernel
  alpha_pointFree := by decide +kernel
  beta_pointFree := by decide +kernel
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide +kernel
  beta_corner := by decide +kernel
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => .W
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

def lensSumGenerator : lensSumLens.Generator where
  points := {((0 : Fin 2), Pt.p), ((1 : Fin 2), Pt.p)}
  card_points := by decide
  alpha_mem := by decide
  beta_mem := by decide

theorem lensSumLens_not_generator_oneCircle (x : lensSumLens.Generator) :
    x.points ≠ {((0 : Fin 2), Pt.p), ((0 : Fin 2), Pt.q)} := by
  intro h
  have hm := x.alpha_mem ⟨1, by decide⟩
  rw [h] at hm
  exact absurd hm (by decide)

end QT.Witnesses.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram
