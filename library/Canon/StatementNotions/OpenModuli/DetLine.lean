/-
The determinant lines of surfaces.
-/
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.StatementNotions.OpenModuli.OpenClosedFamily
import Mathlib.LinearAlgebra.Determinant

/-!
# Determinant lines of surfaces

The determinant line of a surface `S` with the outgoing open boundaries `A` is
`det (H⁰(S) ⊕ H⁰(A)) ⊗ (det H¹(S))⁻¹`.  The exact sequence of the pair `(S, A)` identifies it with
`det H⁰(S, A) ⊗ (det H¹(S, A))⁻¹`.

## Main definitions

* `StatementNotions.OpenModuli.linePower`: powers of determinant lines.
* `StatementNotions.OpenModuli.surfaceLine`: the determinant line of a surface.
* `StatementNotions.OpenModuli.surfaceLine.IsRelative`: its identification with the line of relative
  cohomology.
-/

open AlgebraicTopology ChainFactorization Function Module Set

universe u v w

noncomputable section

namespace StatementNotions.OpenModuli

section Lines

variable (K : Type v) [CommRing K] (d : ℤ) (V W : Type w) [AddCommGroup V] [Module ℤ V]
  [AddCommGroup W] [Module ℤ W]

/-- The families of coordinates, one for each pair of bases of `V` and `W`, that change by the power
`d` of the determinants of changes of bases. -/
def lineCoordinates : Submodule K (∀ m n : ℕ, Basis (Fin m) ℤ V → Basis (Fin n) ℤ W → K) where
  carrier := {s | ∀ m n b b' c c',
    s m n b' c' = ((b.isUnit_det b').unit * (c.isUnit_det c').unit) ^ d • s m n b c}
  add_mem' h h' m n b b' c c' :=
    (congrArg₂ (· + ·) (h m n b b' c c') (h' m n b b' c c')).trans (smul_add _ _ _).symm
  zero_mem' _ _ _ _ _ _ := (smul_zero _).symm
  smul_mem' r _ h m n b b' c c' :=
    (congrArg (r • ·) (h m n b b' c c')).trans (smul_comm _ _ _)

/-- The line `(det V ⊗ (det W)⁻¹)^d` over `K`, for free groups `V` and `W` of finite rank: its
elements are given by their coordinates. -/
def linePower : Type (max v w) := lineCoordinates K d V W

instance : AddCommGroup (linePower K d V W) := Submodule.addCommGroup _

instance : Module K (linePower K d V W) := Submodule.module _

variable {K d V W} {V' W' V'' W'' : Type w} [AddCommGroup V'] [Module ℤ V'] [AddCommGroup W']
  [Module ℤ W'] [AddCommGroup V''] [Module ℤ V''] [AddCommGroup W''] [Module ℤ W'']

theorem unit_det_map (e : V ≃ₗ[ℤ] V') {m : ℕ} (b b' : Basis (Fin m) ℤ V) :
    ((b.map e).isUnit_det (b'.map e)).unit = (b.isUnit_det b').unit := by
  refine Units.ext ?_
  rw [IsUnit.unit_spec, IsUnit.unit_spec, Basis.det_map]
  congr 1
  exact funext fun i => by simp

namespace linePower

/-- The lines of isomorphic groups are isomorphic. -/
def map (e : V' ≃ₗ[ℤ] V) (f : W' ≃ₗ[ℤ] W) : linePower K d V W →ₗ[K] linePower K d V' W' where
  toFun s := ⟨fun m n b c => s.1 m n (b.map e) (c.map f), fun m n b b' c c' =>
    (s.2 m n (b.map e) (b'.map e) (c.map f) (c'.map f)).trans
      (by rw [unit_det_map, unit_det_map])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem map_of_eq_id {e : V ≃ₗ[ℤ] V} {f : W ≃ₗ[ℤ] W} (he : ∀ v, e v = v) (hf : ∀ w, f w = w)
    (s : linePower K d V W) : map e f s = s :=
  Subtype.ext (funext fun m => funext fun n => funext fun _ => funext fun _ =>
    congrArg₂ (s.1 m n) (Basis.eq_of_apply_eq fun _ => he _) (Basis.eq_of_apply_eq fun _ => hf _))

theorem map_of_eq_comp {e : V' ≃ₗ[ℤ] V} {f : W' ≃ₗ[ℤ] W} {e' : V'' ≃ₗ[ℤ] V'} {f' : W'' ≃ₗ[ℤ] W'}
    {e'' : V'' ≃ₗ[ℤ] V} {f'' : W'' ≃ₗ[ℤ] W} (he : ∀ v, e'' v = e (e' v))
    (hf : ∀ w, f'' w = f (f' w)) (s : linePower K d V W) : map e'' f'' s = map e' f' (map e f s) :=
  Subtype.ext (funext fun m => funext fun n => funext fun _ => funext fun _ =>
    congrArg₂ (s.1 m n) (Basis.eq_of_apply_eq fun _ => he _) (Basis.eq_of_apply_eq fun _ => hf _))

end linePower

end Lines

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {A : Set S} {B : Set T}
  (K : Type v) [CommRing K] (d : ℤ)

/-- The power `d` of the line `det (H⁰(S) ⊕ H⁰(A)) ⊗ (det H¹(S))⁻¹` of the pair `(S, A)`. -/
abbrev surfaceLine (A : Set S) := linePower K d
  (relativeCohomology ℤ S ℤ ∅ 0 × relativeCohomology ℤ A ℤ ∅ 0) (relativeCohomology ℤ S ℤ ∅ 1)

/-- The power `d` of the line `det H⁰(S, A) ⊗ (det H¹(S, A))⁻¹` of the pair `(S, A)`. -/
abbrev pairLine (A : Set S) :=
  linePower K d (relativeCohomology ℤ S ℤ A 0) (relativeCohomology ℤ S ℤ A 1)

variable {K d}

/-- The restriction of a map of pairs. -/
def restrictPair (f : C(S, T)) (h : MapsTo f A B) : C(A, B) :=
  ⟨h.restrict f A B, f.continuous.restrict h⟩

/-- A map from `(S, A)` to `(T, B)` is bijective on the groups in the lines of surfaces. -/
def IsLineIso (f : C(S, T)) (h : MapsTo f A B) : Prop :=
  (∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f (mapsTo_empty f ∅))) ∧
    Bijective (relativeCohomology.map ℤ ℤ 0 (restrictPair f h) (mapsTo_empty _ ∅))

/-- The pullback along a map that is bijective on the groups in the lines. -/
def surfaceLine.pull (f : C(S, T)) (h : MapsTo f A B) (hf : IsLineIso f h) :
    surfaceLine K d B →ₗ[K] surfaceLine K d A :=
  linePower.map ((LinearEquiv.ofBijective _ (hf.1 0 two_pos)).prodCongr
    (LinearEquiv.ofBijective _ hf.2)).symm (LinearEquiv.ofBijective _ (hf.1 1 one_lt_two)).symm

/-- The pullback along a map of pairs that is bijective on cohomology. -/
def pairLine.pull (f : C(S, T)) (h : MapsTo f A B)
    (hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) :
    pairLine K d B →ₗ[K] pairLine K d A :=
  linePower.map (LinearEquiv.ofBijective _ (hf 0 two_pos)).symm
    (LinearEquiv.ofBijective _ (hf 1 one_lt_two)).symm

/-- The element `s` is the number `1` in `det H⁰(S) ⊗ det H⁰(A)`: here `H¹(S)` is zero, and the
restriction identifies the other two groups. -/
def surfaceLine.IsOne (s : surfaceLine K d A) : Prop :=
  ∃ (k : ℕ) (x : Basis (Fin k) ℤ (relativeCohomology ℤ S ℤ ∅ 0))
    (y : Basis (Fin k) ℤ (relativeCohomology ℤ A ℤ ∅ 0)) (z : Basis (Fin 0) ℤ _),
    (∀ i, relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id S).restrict A) (mapsTo_empty _ _) (x i) =
      y i) ∧ s.1 _ _ ((x.prod y).reindex finSumFinEquiv) z = 1

/-- The element `t` of the line of the cohomology of `(S, A)` corresponds to `s`: their coordinates
agree at bases that are adapted to the exact sequence
`0 → H⁰(S, A) → H⁰(S) → H⁰(A) → H¹(S, A) → H¹(S) → 0`. -/
def surfaceLine.IsRelative (s : surfaceLine K d A) (t : pairLine K d A) : Prop :=
  ∃ (p q r e : ℕ) (x : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ A 0))
    (x' : Basis (Fin (r + e)) ℤ (relativeCohomology ℤ S ℤ A 1))
    (y : Basis (Fin (r + q)) ℤ (relativeCohomology ℤ A ℤ ∅ 0))
    (z : Basis (Fin (p + q)) ℤ (relativeCohomology ℤ S ℤ ∅ 0))
    (z' : Basis (Fin e) ℤ (relativeCohomology ℤ S ℤ ∅ 1)),
    (∀ i, relativeCohomology.map ℤ ℤ 0 (.id S) (empty_subset A) (x i) = z (i.castAdd q)) ∧
    (∀ i : Fin q, relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id S).restrict A) (mapsTo_empty _ _)
      (z (i.natAdd p)) = y (i.natAdd r)) ∧
    (∀ i : Fin r, relativeCohomology.connecting ℤ ℤ A _ 0 (y (i.castAdd q)) = x' (i.castAdd e)) ∧
    (∀ i : Fin e, relativeCohomology.map ℤ ℤ 1 (.id S) (empty_subset A) (x' (i.natAdd r)) = z' i) ∧
    s.1 _ _ ((z.prod y).reindex finSumFinEquiv) z' = t.1 _ _ x x'

/-- The collars of the outgoing open boundaries in the total space of a family of surfaces. -/
def OpenClosedFamily.outgoingPart {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}
    (X : OpenClosedFamily α β n) : Set (ExtendedSimplex n × X.carrier) :=
  {q | ∃ k z, X.outgoing (.inr k) q.1 z = q.2}

end StatementNotions.OpenModuli
