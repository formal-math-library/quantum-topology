import Canon.QuantumTrace.SLn.Trace
import Canon.QuantumTrace.SLn.TriangleMap.Basic.Sanity
import Canon.Lemmas.FurtherTheory.SLnCutComposite
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.Vanishing
import Canon.Lemmas.FurtherTheorems.SLnNaturality.BalancedTrace
import Canon.Lemmas.QuantumTrace.SLn.AnnulusValue
import Canon.Lemmas.QuantumTrace.SLn.Classical.LimitValues
import Canon.Lemmas.QuantumTrace.SLn.ConstantFamily
import Canon.Lemmas.QuantumTrace.SLn.Existence
import Canon.Lemmas.QuantumTrace.SLn.TraceArcValues
import Canon.Lemmas.QuantumTrace.SLn.TraceUnique
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Lemmas.Skein.SLnCounit.RowBalance
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem

/-!
# Tests of the quantum trace

On one triangle and on two disjoint triangles a quantum trace has the corner values, in the torus
of the whole surface.  For every `n ≥ 2`, ring and parameter there is exactly one quantum trace, and
for `n = 1` there is none.  A family that is compatible with cutting and right on single triangles
need not be a quantum trace, nor a family that is right on all disjoint triangles.  The two clauses
are the source's definition: cut the surface into triangles, then take the trace of the triangles.
Every quantum trace is a map from the reduced skein algebra to the balanced part of the torus, and
at `1` it has the classical values on an unknot, on the core of a glued annulus and on every simple
generic tight loop, where it is the trace of the monodromy.
-/

noncomputable section

namespace Skein.SLnTraceSanity

open scoped Manifold ContDiff
open Set Surface Teichmuller TriangleMapSanity

/-- The sides of two disjoint triangles. -/
def pairSide : Fin 2 → Fin 3 → Fin 2 × Fin 3 := fun f k => (f, k)

/-- No side of the two triangles is glued. -/
theorem fact_sideLeTwo_pairSide : Fact (SideLeTwo pairSide) :=
  ⟨fun _ _ _ hpq _ => Or.inl hpq⟩

attribute [local instance] fact_sideLeTwo_pairSide

/-- Two disjoint triangles. -/
def pair : IdealTriangulation (IdealRealization pairSide) (Fin 2) (Fin 2 × Fin 3) :=
  IdealTriangulation.ofSide pairSide (fun e => ⟨e.1, e.2, rfl⟩) Fact.out

/-- The two triangles are smooth. -/
theorem isSmooth_pair : pair.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  ⟨finrank_euclideanSpace_fin, fun f =>
    ⟨IdealRealization.planeFace pairSide f,
      fun _ hp => IdealRealization.planeFace_of_mem f hp,
      IdealRealization.contMDiffOn_planeFace f,
      fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace f hp⟩⟩

/-- An arc around each corner of either triangle, with any states. -/
theorem exists_isSimpleArc_pair (n : ℕ) (f : Fin 2) (a : Fin 3) (s t : Fin n) :
    ∃ W : FramedWeb (𝓡∂ 2) (IdealRealization pairSide) n,
      W.IsSimpleArc (pair.edgeSet (pair.side f a)) (pair.edgeSet (pair.side f (a + 2))) s t := by
  have hk : a + 2 + 1 = a := by revert a; decide
  obtain ⟨γ, hγ, h0, h1, hi, hv⟩ :=
    exists_isWebParam_corner (side := pairSide) (fun _ _ h => h) f (a + 2) n false
  simp only [cond_false, hk] at h0 h1
  refine ⟨⟨_, _, _, 0, 1, _, _, fun _ b => bif b then t else s, hγ, rfl, rfl, rfl⟩,
    ⟨γ, hγ, rfl, rfl, rfl, h0 ▸ ?_, h1 ▸ ?_, hi, hv⟩⟩ <;>
  exact ⟨f, _, _, rfl, sideAt_add_two _ _, rfl⟩

variable {R : Type} [CommRing R] {w : Rˣ} {n : ℕ}

/-- A family of homomorphisms from the skein algebras to the tori, in the lowest universe. -/
abbrev Family (n : ℕ) (w : Rˣ) : Type 1 :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)

variable {Tr Tr' : Family n w}

/-- On one triangle a quantum trace has the corner values: the quantum transport matrices give the
value of every stated arc around a corner, in both directions. -/
theorem trace_triangle (hTr : IsSLnQuantumTrace n w Tr) :
    IsSLnTriangleMap.HasArcValues w ModelTriangle.triangulation.{0} ()
      (Tr ModelTriangle.{0} ModelTriangle.orientation Unit (Fin 3) ModelTriangle.triangulation.{0}
        ModelTriangle.isSmooth_triangulation) :=
  hTr.hasArcValues ModelTriangle.isSmooth_triangulation (fun _ _ h => Prod.ext rfl h) ()

/-- On two disjoint triangles an arc with equal states in either triangle goes to the monomial of
that triangle in the torus of both. -/
theorem trace_pair (hTr : IsSLnQuantumTrace n w Tr) (f : Fin 2) (a : Fin 3) (s : Fin n)
    (W : FramedWeb (𝓡∂ 2) (IdealRealization pairSide) n)
    (hW : W.IsSimpleArc (pair.edgeSet (pair.side f a)) (pair.edgeSet (pair.side f (a + 2))) s s) :
    Tr (IdealRealization pairSide) IdealRealization.orientation (Fin 2) (Fin 2 × Fin 3) pair
        isSmooth_pair (StatedSLnSkein.mk IdealRealization.orientation R (w ^ n) W) =
      QuantumTorus.e w (pair.nForm n) (triangleExponent pair f fun b =>
        (if n ≤ (s : ℕ) + b.1 a then (n : ℤ) else 0) - b.1 a) :=
  (((hTr.hasArcValues isSmooth_pair (fun _ _ h => h) f).2 a s s W).1 hW).trans
    (slnCornerValue_self w pair f a s)

/-! ### Twisted families -/

/-- The character of a torus that multiplies a monomial by `c` to the sum, over all faces, of the
exponents at the small vertices of the face. -/
def faceScale {S F E : Type} [TopologicalSpace S] [Fintype F] (w : Rˣ)
    (lam : IdealTriangulation S F E) (n : ℕ) (c : Rˣ) :
    FockGoncharovTorus R w lam n →ₐ[R] FockGoncharovTorus R w lam n :=
  QuantumTorus.lift
    (fun k => ((c ^ (∑ f, ∑ b : SmallVertex n, k (lam.smallVertex f b)) : Rˣ) : R) •
      QuantumTorus.e w (lam.nForm n) k)
    (fun k l => by
      simp only [smul_mul_smul_comm, QuantumTorus.e_mul_e, smul_smul, Pi.add_apply,
        Finset.sum_add_distrib, zpow_add, Units.val_mul]
      congr 1
      ring)
    (by simp [QuantumTorus.e_zero])

/-- The character is compatible with cutting. -/
theorem faceScale_comp_cutting {S S₀ F E E₀ : Type} [TopologicalSpace S] [TopologicalSpace S₀]
    [Fintype F] {lam : IdealTriangulation S F E} {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (c : Rˣ) :
    (faceScale w lam₀ n c).comp (FockGoncharovTorus.cutting w hpr n) =
      (FockGoncharovTorus.cutting w hpr n).comp (faceScale w lam n c) := by
  refine QuantumTorus.algHom_ext fun k => ?_
  have hv (f : F) (b : SmallVertex n) :
      FockGoncharovTorus.projectVertex hpr (lam₀.smallVertex f b) = lam.smallVertex f b :=
    Subtype.ext (hpr f _)
  simp only [AlgHom.comp_apply, faceScale, FockGoncharovTorus.cutting, QuantumTorus.lift_e,
    map_smul, hv]

/-- The twist of a family by the character on the surfaces with at least `m` faces. -/
def twist (m : ℕ) (c : Rˣ) (Tr : Family n w) : Family n w :=
  fun S _ _ _ o F E _ lam h =>
    (faceScale w lam n (if m ≤ Nat.card F then c else 1)).comp (Tr S o F E lam h)

/-- A twisted quantum trace is compatible with cutting. -/
theorem twist_comp_splittingHom (m : ℕ) (c : Rˣ) (hTr : IsSLnQuantumTrace n w Tr) {S S₀ : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {F E E₀ : Type}
    [Fintype F] {lam : IdealTriangulation S F E} {lam₀ : IdealTriangulation S₀ F E₀}
    (h : lam.IsSmooth (𝓡∂ 2) o) (h₀ : lam₀.IsSmooth (𝓡∂ 2) o₀) {a b : Set S₀} {pr : S₀ → S}
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x)
    {θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n)}
    (hθ : StatedSLnSkein.IsSplittingHom a b pr θ) :
    (twist m c Tr S₀ o₀ F E₀ lam₀ h₀).comp θ =
      (FockGoncharovTorus.cutting w hpr n).comp (twist m c Tr S o F E lam h) := by
  rw [twist, twist, AlgHom.comp_assoc, hTr.1 S S₀ o o₀ F E E₀ lam lam₀ h h₀ a b pr hpr θ hθ,
    ← AlgHom.comp_assoc, faceScale_comp_cutting, AlgHom.comp_assoc]

/-- A twisted quantum trace is none, already when the twist is made only on the surfaces with two
or more faces: the triangle clause speaks of every disjoint union of triangles, and compatibility
with cutting does not replace it. -/
theorem not_isSLnQuantumTrace_twist (Tr : Family 2 (1 : ℚˣ))
    (hTr : IsSLnQuantumTrace 2 (1 : ℚˣ) Tr) {m : ℕ} (hm : m ≤ 2) :
    ¬ IsSLnQuantumTrace 2 (1 : ℚˣ) (twist m (Units.mk0 2 two_ne_zero) Tr) := by
  intro hψ
  obtain ⟨W, hW⟩ := exists_isSimpleArc_pair 2 0 0 0 0
  have h1 := trace_pair hTr 0 0 0 W hW
  have h2 := trace_pair hψ 0 0 0 W hW
  rw [twist, AlgHom.comp_apply, h1, if_pos (by simpa using hm), faceScale,
    QuantumTorus.lift_e] at h2
  have h3 := congrArg (QuantumTorus.basis (1 : ℚˣ) (pair.nForm 2)).repr h2
  simp only [map_smul, QuantumTorus.repr_e, Finsupp.smul_single, smul_eq_mul, mul_one] at h3
  have h4 := Finsupp.single_injective _ h3
  have hsum : ∑ f, ∑ b : SmallVertex 2, triangleExponent pair 0 (fun b : SmallVertex 2 =>
      (if 2 ≤ ((0 : Fin 2) : ℕ) + b.1 0 then (2 : ℤ) else 0) - b.1 0) (pair.smallVertex f b) =
        -2 := by
    simp only [FurtherTheorems.SLnQuantumTrace.triangleExponent_smallVertex (τ := pair)
      (fun _ _ h => h)]
    decide
  rw [Nat.cast_ofNat] at h4
  rw [hsum] at h4
  norm_num [Units.val_zpow_eq_zpow_val] at h4

/-! ### Existence -/

/-- For every `n ≥ 2`, ring and parameter there is exactly one quantum trace, on all surfaces at
once. -/
theorem existsUnique_trace {n : ℕ} (hn : 2 ≤ n) (w : Rˣ) :
    ∃! Tr : Family n w, IsSLnQuantumTrace n w Tr := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, hε, hval⟩ := SLnCounit.exists_isEvaluation (w ^ n) hn
  refine existsUnique_of_exists_of_unique
    (SLnTriangle.exists_isSLnQuantumTrace_of_isEvaluation hn w hε
      (fun _ _ _ hL hG _ hj => SLnCounit.exists_signCount_eq_of_isValue (w ^ n) hval hL hG hj)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
        (h.existsUnique_isSLnSplittingHom hn (w ^ n)).exists))
    fun _ _ h h' => ?_
  funext S _ _ _ o F E _ lam hlam
  exact FurtherTheorems.SLnNaturality.trace_eq hn h h' hlam

/-- For `n = 2` there is a quantum trace over the integers at `1`. -/
theorem exists_trace_two : ∃ Tr : Family 2 (1 : ℤˣ), IsSLnQuantumTrace 2 (1 : ℤˣ) Tr :=
  (existsUnique_trace le_rfl (1 : ℤˣ)).exists

/-- For `n = 1` there is no quantum trace: the source has `n ≥ 2`. -/
theorem not_isSLnQuantumTrace_one (w : Rˣ) (Tr : Family 1 w) : ¬ IsSLnQuantumTrace 1 w Tr :=
  fun hTr => absurd hTr.2.1 (by decide)

/-! ### Bad arcs and balanced image -/

/-- Every quantum trace kills the bad arcs, with either direction, at every corner of every
disjoint union of triangles. -/
theorem trace_bad (hTr : IsSLnQuantumTrace n w Tr) {D : Type} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) D} {F E : Type} [Fintype F]
    {τ : IdealTriangulation D F E} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (a : Fin 3)
    {s t : Fin n} (h : s < t) (W : FramedWeb (𝓡∂ 2) D n)
    (hW : W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t ∨
      W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s) :
    Tr D o F E τ hτ (StatedSLnSkein.mk o R (w ^ n) W) = 0 :=
  hasArcValues_bad _ _ _ (hTr.hasArcValues hτ hinj f) a h W hW

open FurtherTheorems.SLnQuantumTrace in
/-- The source's map: on every triangulated surface, glued or not, each quantum trace is one
homomorphism from the reduced skein algebra to the balanced part of the torus. -/
theorem exists_reduced_balanced (hTr : IsSLnQuantumTrace n w Tr) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type} [Fintype F]
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! φ : ReducedSLnSkein n o R (w ^ n) →ₐ[R] balanced w lam n,
      ∀ x, Tr S o F E lam h x = φ (.ofStated n o R (w ^ n) x) := by
  have hs : Function.Surjective (ReducedSLnSkein.ofStated n o R (w ^ n)) :=
    RingCon.mk'_surjective _
  obtain ⟨φ, hφ⟩ := FurtherTheorems.SLnInjective.exists_reduced_trace hTr.2.1 hTr h
  refine ⟨φ.codRestrict _ fun y => ?_, fun x => (hφ x).symm, fun ψ hψ =>
    AlgHom.ext fun y => Subtype.ext ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    exact hφ x ▸ FurtherTheorems.SLnNaturality.trace_mem_balanced hTr.2.1 hTr h x
  · obtain ⟨x, rfl⟩ := hs y
    exact (hψ x).symm.trans (hφ x).symm

/-! ### The source's definition -/

/-- Every triangulated surface is cut into disjoint triangles by some composite of cuttings, and
then every quantum trace, read in the torus of the triangles, is this composite followed by the
quantum trace of the triangles. -/
theorem trace_composite {n : ℕ} (hn : 2 ≤ n) (w : Rˣ) (S : Type) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (F E : Type) [Fintype F]
    (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type)
      (τ : IdealTriangulation D F E₀) (hτ : τ.IsSmooth (𝓡∂ 2) oD) (p : D → S)
      (θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n))
      (hc : FurtherTheory.IsCutComposite lam τ p θ)
      (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2),
        ∀ Tr : Family n w, IsSLnQuantumTrace n w Tr → ∀ x,
          FockGoncharovTorus.cutting w hc.map_faceMap n (Tr S o F E lam h x) =
            FurtherTheorems.SLnQuantumTrace.triangleTrace hn w hτ hinj
              (.ofStated n oD R (w ^ n) (θ x)) := by
  obtain ⟨D, _, _, _, oD, E₀, τ, hτ, p, θ, hinj, hc⟩ :=
    FurtherTheory.exists_isCutComposite_triangles (n := n) (w := w)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg =>
        (hg.existsUnique_isSLnSplittingHom hn (w ^ n)).exists) S o E lam h
  exact ⟨D, _, _, _, oD, E₀, τ, hτ, p, θ, hc, hinj, fun Tr hTr x =>
    (AlgHom.congr_fun (hc.trace_comp hTr h hτ) x).symm.trans
      (hTr.2.2 D oD F E₀ τ hτ hinj (θ x))⟩

/-- The two clauses are the source's definition: for `n ≥ 2` a family is a quantum trace exactly
when on every surface, for each composite of cuttings into disjoint triangles, it is that
composite followed by the quantum trace of the triangles, read in the torus of the surface through
the cutting embedding. -/
theorem trace_iff_composite {n : ℕ} (hn : 2 ≤ n) (w : Rˣ) (Tr : Family n w) :
    IsSLnQuantumTrace n w Tr ↔
      ∀ (S D : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
        [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) S)
        (oD : Manifold.Orientation (𝓡∂ 2) D) (F E E₀ : Type) [Fintype F]
        (lam : IdealTriangulation S F E) (τ : IdealTriangulation D F E₀)
        (h : lam.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) oD) (p : D → S)
        (θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n))
        (hc : FurtherTheory.IsCutComposite lam τ p θ)
        (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (x),
          FockGoncharovTorus.cutting w hc.map_faceMap n (Tr S o F E lam h x) =
            FurtherTheorems.SLnQuantumTrace.triangleTrace hn w hτ hinj
              (.ofStated n oD R (w ^ n) (θ x)) := by
  refine ⟨fun hTr S D _ _ _ _ _ _ o oD F E E₀ _ lam τ h hτ p θ hc hinj x =>
    (AlgHom.congr_fun (hc.trace_comp hTr h hτ) x).symm.trans
      (hTr.2.2 D oD F E₀ τ hτ hinj (θ x)), fun H => ⟨?_, hn, ?_⟩⟩
  · intro S S₀ _ _ _ _ _ _ o o₀ F E E₁ _ lam lam₀ h h₀ a b pr hpr θ hθ
    obtain ⟨D, _, _, _, oD, E₀, τ, hτ, p, φ, hinj, hc⟩ :=
      FurtherTheory.exists_isCutComposite_triangles (n := n) (w := w)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg =>
          (hg.existsUnique_isSLnSplittingHom hn (w ^ n)).exists) S₀ o₀ E₁ lam₀ h₀
    refine AlgHom.ext fun x => FockGoncharovTorus.injective_cutting hc.map_faceMap n ?_
    have e₀ := H S₀ D o₀ oD F E₁ E₀ lam₀ τ h₀ hτ p φ hc hinj (θ x)
    have e := H S D o oD F E E₀ lam τ h hτ (pr ∘ p) _ (.cut h₀ hpr hθ hc) hinj x
    rw [← FockGoncharovTorus.cutting_comp_cutting hc.map_faceMap hpr] at e
    exact e₀.trans e.symm
  · intro D _ _ _ o F E _ τ hτ hinj x
    have e := H D D o o F E E τ τ hτ hτ id _ (.refl τ) hinj x
    rwa [FockGoncharovTorus.cutting_eq_id] at e

/-- For `n = 2` some quantum trace is, on every surface, glued or not, the cutting into the faces
followed by one map of the model triangle with the corner values, read in the torus of the
surface. -/
theorem exists_trace_two_composite (w : ℚˣ) :
    ∃ (Tr : Family 2 w) (φ₀ : StatedSLnSkein 2 ModelTriangle.orientation.{0} ℚ (w ^ 2) →ₐ[ℚ]
        FockGoncharovTorus ℚ w ModelTriangle.triangulation.{0} 2),
      IsSLnQuantumTrace 2 w Tr ∧
      IsSLnTriangleMap.HasArcValues w ModelTriangle.triangulation () φ₀ ∧
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type) (E : Type)
        [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
        ∃ χ, lam.IsFaceMapFamily ModelTriangle.triangulation χ ∧
          SLnTriangle.IsCutTrace φ₀ lam χ
            ((SLnTriangle.toFaceTorus 2 lam w).comp (Tr S o F E lam h)) := by
  obtain ⟨ε, hε, hval⟩ := SLnCounit.exists_isEvaluation (R := ℚ) (w ^ 2) (le_refl 2)
  obtain ⟨φ₀, hφ, hhom⟩ := SLnTriangle.exists_homogeneous_triangleMap.{0} (le_refl 2) w hε
    (fun _ _ _ hL hG _ hj => SLnCounit.exists_signCount_eq_of_isValue (w ^ 2) hval hL hG hj)
  obtain ⟨Tr, hTr, hcut⟩ := SLnTriangle.exists_isSLnQuantumTrace (by omega)
    ModelTriangle.isSmooth_triangulation hφ hhom (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
      (h.existsUnique_isSLnSplittingHom (le_refl 2) (w ^ 2)).exists)
  exact ⟨Tr, φ₀, hTr, hφ.2, hcut⟩

/-! ### Classical values -/

/-- At `1` a quantum trace sends a knot over a contractible curve without double points, on a
glued surface as on any other, to `(-1) ^ (n - 1) * n`: the classical value of the unknot. -/
theorem trace_unknot {n : ℕ} (hn : 2 ≤ n) {Tr : Family n (1 : ℂˣ)}
    (hTr : IsSLnQuantumTrace n (1 : ℂˣ) Tr) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {F E : Type} [Fintype F]
    (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)} (hα : IsGenericLoop (𝓡∂ 2) α) (hinj : Function.Injective α)
    (hnull : α.Nullhomotopic) {W : FramedWeb (𝓡∂ 2) S n} (hW : W.IsVerticalKnot α)
    (x : lam.smallVertices n → ℂˣ) :
    FockGoncharovTorus.eval x (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
      (-1) ^ (n - 1) * n := by
  have h0 : {p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p} = (∅ : Set S) :=
    eq_empty_iff_forall_notMem.2 fun p ⟨a, b, hab, ha, hb⟩ => hab (hinj (ha.trans hb.symm))
  rw [((classicalLimit_of_splitting (by omega)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h' => h'.existsUnique_isSLnSplittingHom hn _)
    Tr hTr o lam h hα).2 W x hW).2 hnull, h0, ncard_empty, zero_add, mul_one]

/-- On the knot over the core of the annulus of two triangles, glued along two edges, a quantum
trace at `q = 1` is the trace of the monodromy of a left and a right turn. -/
theorem trace_annulus_core (Tr : Family 2 (1 : ℂˣ)) (hTr : IsSLnQuantumTrace 2 (1 : ℂˣ) Tr)
    (W : FramedWeb (𝓡∂ 2) (IdealRealization annulusSide) 2) (hW : W.IsVerticalKnot annulusCore)
    (x : annulusTriangulation.smallVertices 2 → ℂˣ) :
    FockGoncharovTorus.eval x (Tr (IdealRealization annulusSide) IdealRealization.orientation
        (Fin 2) (Fin 4) annulusTriangulation isSmooth_annulusTriangulation
        (StatedSLnSkein.mk IdealRealization.orientation ℂ ((1 : ℂˣ) ^ 2) W)) =
      (annulusTriangulation.monodromy 2 x [(0, 2, some true, 0), (1, 2, some false, 0)]).trace :=
  hTr.eval_annulusCore le_rfl hW x

/-- The classical limit of Lê and Yu's characterisation follows from the two clauses: at `1` every
quantum trace takes, on a vertically framed knot over a simple generic tight loop of any surface,
the Fock–Goncharov trace, the trace of the monodromy along the loop. -/
theorem trace_simpleLoop {n : ℕ} (hn : 2 ≤ n) {Tr : Family n (1 : ℂˣ)}
    (hTr : IsSLnQuantumTrace n (1 : ℂˣ) Tr) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type} [Fintype F]
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)} (hinj : Function.Injective α) (hα : IsGenericLoop (𝓡∂ 2) α)
    {l : List (F × Fin 3 × Bool)} (hl : lam.IsTightLoop α l) {W : FramedWeb (𝓡∂ 2) S n}
    (hW : W.IsVerticalKnot α) (x : lam.smallVertices n → ℂˣ) :
    FockGoncharovTorus.eval x (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
      (lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace :=
  hTr.eval_simpleTightLoop hn h hinj hα hl hW x

/-- A family can have the right values on every disjoint union of triangles and be no quantum
trace: constant on the glued annulus, it is not compatible with cutting. -/
theorem exists_triangleFamily_not_trace : ∃ Tr : Family 2 (1 : ℂˣ),
    (∀ (D : Type) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
      [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) D)
      (F : Type) (E : Type) [Fintype F] (τ : Surface.IdealTriangulation D F E)
      (hτ : τ.IsSmooth (𝓡∂ 2) o)
      (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (x),
        Tr D o F E τ hτ x = FurtherTheorems.SLnQuantumTrace.triangleTrace le_rfl (1 : ℂˣ) hτ hinj
          (.ofStated 2 o ℂ ((1 : ℂˣ) ^ 2) x)) ∧
    ¬ IsSLnQuantumTrace 2 (1 : ℂˣ) Tr := by
  obtain ⟨Tr, htri, hconst⟩ := exists_constant_triangleFamily (n := 2) le_rfl
  refine ⟨Tr, fun D _ _ _ o F E _ τ hτ hinj =>
    (FurtherTheorems.SLnQuantumTrace.forall_hasArcValues_iff le_rfl hτ hinj).1 fun f =>
      (htri D o F E τ hτ hinj f).2, fun hTr => ?_⟩
  obtain ⟨W, hW⟩ := exists_isVerticalKnot_annulusCore 2
  obtain ⟨x, y, hxy⟩ := exists_trace_monodromy_annulusCore_ne
  exact hxy ((trace_annulus_core Tr hTr W hW x).symm.trans
    ((hconst W x y).trans (trace_annulus_core Tr hTr W hW y)))

end Skein.SLnTraceSanity

end
