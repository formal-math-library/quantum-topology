/-
The intersection form on the first homology of a surface of finite type.
-/
import Canon.Lemmas.Surface.PolygonIntersection.Pairing
import Canon.Skein.Surface.SimpleDiagram

/-!
# The algebraic intersection number

Two loops of a surface of finite type that meet transversally inside the open cell of the polygon
have a signed number of crossings.  Exactly one bilinear pairing on the first homology of the
closed surface has these numbers as its values; it is the intersection form, and a surface with
punctures takes it from the closed surface.

## Main definitions

* `FiniteTypeSurface.intersectionForm g V`: the intersection form on first homology.
* `FiniteTypeSurface.algebraicIntersection`: its value on the classes of two loops.
* `FiniteTypeSurface.diagramAlgebraicIntersection`: the algebraic intersection number of two
  diagrams.
-/

noncomputable section

open CategoryTheory Set Topology SurfaceFramedLink
open scoped unitInterval

variable {g : ℕ} {V : Finset (ClosedSurface g)}

namespace FiniteTypeSurface

/-- Near `s` the loop `γ` runs in the open cell of the polygon, with velocity `v` at `s` for the
counterclockwise parametrisation of the circle. -/
def HasCellVelocity (γ : Circle → FiniteTypeSurface g V) (s : Circle) (v : ℂ) : Prop :=
  ∃ z : ℝ → Metric.ball (0 : ℂ) 1,
    HasDerivAt (fun t => (z t : ℂ)) v 0 ∧
      ∀ᶠ t in 𝓝 0, (γ (s * Circle.exp t)).1 =
        Quotient.mk _ ⟨z t, Metric.ball_subset_closedBall (z t).2⟩

/-- Two loops are isotopic: they are the ends of a homotopy through embedded loops. -/
def IsLoopIsotopic (α α' : C(Circle, FiniteTypeSurface g V)) : Prop :=
  ∃ H, Canon.Skein.IsLoopIsotopy H α α'

/-- `n` is the signed number of crossings of two loops that meet finitely often, each time
transversally and inside the open cell of the polygon. -/
def IsSignedCount (α β : C(Circle, FiniteTypeSurface g V)) (n : ℤ) : Prop :=
  ∃ v w : Circle → ℂ,
    (∀ s t, α s = β t →
      HasCellVelocity α s (v s) ∧ HasCellVelocity β t (w t) ∧ crossingSign (v s) (w t) ≠ 0) ∧
    {p : Circle × Circle | α p.1 = β p.2}.Finite ∧
    n = ∑ᶠ p ∈ {p : Circle × Circle | α p.1 = β p.2}, crossingSign (v p.1) (w p.2)

/-- `n` is a signed number of crossings of some loops isotopic to `α` and `β`. -/
def IsAlgebraicIntersection (α β : C(Circle, FiniteTypeSurface g V)) (n : ℤ) : Prop :=
  ∃ α' β', IsLoopIsotopic α α' ∧ IsLoopIsotopic β β' ∧ IsSignedCount α' β' n

/-- The loop class is the class of the free loop. -/
theorem loopClass_eq_freeClass {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    loopClass ℤ γ = Surface.PolygonIntersection.freeClass γ := by
  rw [Surface.PolygonIntersection.freeClass_eq_loopClass]
  refine (ModuleCat.mono_iff_injective (((TopCat.toSSet.obj (TopCat.of X)).chainComplex
    (ModuleCat.of ℤ ℤ)).homologyι 1)).1 inferInstance ?_
  refine Eq.trans ?_ (Hurewicz.homologyι_loopClass_mk _ _).symm
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).homology_π_ι 1)) _).trans ?_
  refine (congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).liftCycles_i _ 0
      (ChainComplex.next_nat_succ 0) (ιChainComplex_loopSimplex_d ℤ γ))) 1)).trans ?_
  have e : loopSimplex γ = Hurewicz.pathSimplex ((Circle.loop 0 1).map γ.continuous) := by
    rw [loopSimplex, Equiv.symm_apply_eq]
    refine TopCat.hom_ext (ContinuousMap.ext fun t => ?_)
    simp [loopPath, Hurewicz.pathSimplex, Hurewicz.mapSimplex, Circle.loop, TopCat.toSSetObj₁Equiv]
    change γ (Circle.exp (2 * Real.pi * t.down)) = γ (Circle.exp
      ((stdSimplexHomeomorphUnitInterval (TopCat.stdSimplexHomeomorphI.symm t) : ℝ) * (2 * Real.pi)))
    rw [show stdSimplexHomeomorphUnitInterval (TopCat.stdSimplexHomeomorphI.symm t) = t.down from
      congrArg ULift.down (TopCat.stdSimplexHomeomorphI.apply_symm_apply t), mul_comm]
  rw [e]
  rfl

/-- A pairing on the first homology of the closed surface takes the classes of any two loops
that meet transversally inside the open cell to their signed number of crossings. -/
def RestrictsToIntersection
    (B : Surface.PolygonIntersection.Homology (ClosedSurface g) →+
      Surface.PolygonIntersection.Homology (ClosedSurface g) →+ ℤ) : Prop :=
  ∀ (α β : C(Circle, FiniteTypeSurface g ∅)) (n : ℤ), IsSignedCount α β n →
    B (loopClass ℤ (toCompletion.comp α)) (loopClass ℤ (toCompletion.comp β)) = n

/-- The pairing of the windings counts crossings. -/
theorem restrictsToIntersection_pairing (g : ℕ) :
    RestrictsToIntersection (Surface.PolygonIntersection.pairing g) := by
  rintro α β n ⟨v, w, hvw, hfin, rfl⟩
  rw [loopClass_eq_freeClass, loopClass_eq_freeClass]
  have hset : {p : Circle × Circle | toCompletion.comp α p.1 = toCompletion.comp β p.2} =
      {p : Circle × Circle | α p.1 = β p.2} :=
    Set.ext fun _ => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  refine (Surface.PolygonIntersection.pairing_eq_finsum (v := v) (w := w) (fun s t e => ?_)
    (hset.symm ▸ hfin)).trans (by rw [hset]; rfl)
  obtain ⟨h1, h2, h3⟩ := hvw s t (Subtype.ext e)
  exact ⟨h1, h2, fun h0 => h3 (by
    rw [crossingSign, show (v s).re * (w t).im - (v s).im * (w t).re = 0 from h0, sign_zero,
      SignType.coe_zero])⟩

/-- Exactly one pairing on the first homology of the closed surface counts crossings. -/
theorem existsUnique_restrictsToIntersection (g : ℕ) :
    ∃! B, RestrictsToIntersection (g := g) B := by
  refine ⟨Surface.PolygonIntersection.pairing g, restrictsToIntersection_pairing g, fun B hB => ?_⟩
  refine Surface.PolygonIntersection.pairing_unique fun α β v w hvw hfin => ?_
  let up : C(ClosedSurface g, FiniteTypeSurface g ∅) :=
    ⟨fun x => ⟨x, Finset.notMem_empty x⟩, by fun_prop⟩
  have hset : {p : Circle × Circle | up.comp α p.1 = up.comp β p.2} =
      {p : Circle × Circle | α p.1 = β p.2} :=
    Set.ext fun _ => ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  have hn := hB (up.comp α) (up.comp β) _ ⟨v, w, fun s t e => by
    obtain ⟨h1, h2, h3⟩ := hvw s t (congrArg Subtype.val e)
    refine ⟨h1, h2, fun h0 => h3 ?_⟩
    rw [crossingSign] at h0
    by_contra hne
    change Surface.PolygonIntersection.det (v s) (w t) ≠ 0 at hne
    change (SignType.sign (Surface.PolygonIntersection.det (v s) (w t)) : ℤ) = 0 at h0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [sign_neg hlt] at h0
    · simp [sign_pos hgt] at h0, hset.symm ▸ hfin, rfl⟩
  rw [loopClass_eq_freeClass, loopClass_eq_freeClass] at hn
  rw [hset] at hn
  exact hn

/-- The intersection form `ω` on first homology.  On the closed surface it is the bilinear
pairing whose value on the classes of two loops is their signed number of crossings, for all loops
that meet transversally inside the open cell; a surface with punctures takes its value in the
closed surface.

See more: fkl-unicity p.13
Convention: crossings are read inside the open cell of the polygon model; exactly one pairing on the closed surface has these values (`existsUnique_restrictsToIntersection`), so no choice enters. -/
def intersectionForm (g : ℕ) (V : Finset (ClosedSurface g)) :
    FirstHomology g V →+ (FirstHomology g V →+ ℤ) :=
  let fill : FirstHomology g V →+ Surface.PolygonIntersection.Homology (ClosedSurface g) :=
    (Surface.PolygonIntersection.homologyMap toCompletion).toAddMonoidHom
  ((existsUnique_restrictsToIntersection g).exists.choose.comp fill).compl₂ fill

/-- The algebraic intersection number of two oriented loops: the intersection form of their
classes. -/
def algebraicIntersection (α β : C(Circle, FiniteTypeSurface g V)) : ℤ :=
  intersectionForm g V (loopClass ℤ α) (loopClass ℤ β)

/-- The algebraic intersection number `ω(L, L')` of two diagrams, each loop oriented by its
parametrisation: the sum over the pairs of their loops.

See more: fkl-unicity p.13
Convention: orientations are those of the parametrisations; a pair of loops counts the intersection form of its homology classes, which is the signed number of crossings of transverse representatives inside the open cell. -/
def diagramAlgebraicIntersection (L L' : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) : ℤ :=
  ∑ k, ∑ l, algebraicIntersection (coreLoop L k) (coreLoop L' l)

end FiniteTypeSurface
