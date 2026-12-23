/-
Tests for maps of supermanifolds and of families of super Euclidean lines to manifolds.
-/
import Canon.Lemmas.Checks.Supergeometry.SheafMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.OrdinaryManifold
import Canon.Lemmas.FurtherTheory.StolzTeichner.SmoothMaps
import Canon.Lemmas.Published5.ComplexSupermanifold
import Canon.Supergeometry.EuclideanLine.Map
import Canon.Lemmas.Checks.Supergeometry.GlobalFunctions
import Canon.Lemmas.Supergeometry.DomainMaps
import Canon.Lemmas.Supergeometry.LineMaps
import Canon.Lemmas.Supergeometry.LinePointPath

/-!
# Tests for `MapToManifold` and `LineMap`

Maps to a manifold are the morphisms of ringed spaces, and from an ordinary manifold the smooth
maps. Maps to the line are the even functions, and maps of `ℝ^{1|1}` to it the smooth functions of
time; the projection `S × ℝ^{1|1} → ℝ`, its translates and base changes; a map that differs from a
constant only away from `t = 0`.
-/

noncomputable section

section Tests

open TopologicalSpace Set
open scoped Manifold ContDiff

universe u

namespace Supermanifold.MapSanity

open SuperCommAlgebra (LinePoint LineIsometry)
open Supermanifold.LineWitness

/-- Each map is the pullback of global functions along exactly one morphism of ringed spaces. -/
theorem toGlobal_bijective : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space X] [SecondCountableTopology X] (S : Supermanifold.{0}),
    Function.Bijective (SheafMap.toGlobal : SheafMap I X S → MapToManifold I X S) := by
  intro E _ _ H _ I X _ _ _ _ _ _ _ S
  exact SheafMap.toGlobal_bijective

/-- The maps of an open subset of `ℝ^p`, as a supermanifold, are the smooth maps of manifolds: the
pullback of a function is its composite with the smooth map. -/
theorem exists_equiv_contMDiffMap : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space X] [SecondCountableTopology X] {p : ℕ}
    (W : Opens (EuclideanSpace ℝ (Fin p))),
    ∃ e : MapToManifold I X (superDomain p 0 W) ≃ C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; I, X⟯,
      ∀ (φ : MapToManifold I X (superDomain p 0 W)) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (x : W),
        (φ.pullback f).1 ⟨x.1, x, trivial, rfl⟩ = algebraMap ℝ _ (f (e φ x)) := by
  intro E _ _ H _ I X _ _ _ _ _ _ _ p W
  exact Checks.GlobalFunctions.exists_equiv_contMDiffMap (Nat.zero_le 1) W

/-- The maps to the line are the even functions. -/
theorem mapToLine_bijective : ∀ S : Supermanifold.{0}, Function.Bijective
    (fun φ : MapToManifold 𝓘(ℝ) ℝ S =>
      (⟨φ.pullback lineCoord, φ.parity_pullback lineCoord⟩ :
        {a : S.functions ⊤ // (S.functions ⊤).parity a = a})) := by
  intro S
  refine ⟨fun φ ψ h => MapToManifold.ext ?_, fun a => ⟨toLine a.1 a.2, Subtype.ext ?_⟩⟩
  · rw [eq_smoothEval φ.pullback, eq_smoothEval ψ.pullback]
    exact congrArg smoothEval (congrArg Subtype.val h)
  · exact smoothEval_lineCoord _

/-- No map of the superpoint to the line pulls the coordinate back to the odd generator. -/
theorem pullback_ne_oddCoord :
    ∀ φ : MapToManifold 𝓘(ℝ) ℝ oddPoint, φ.pullback lineCoord ≠ oddCoord ⊤ := by
  intro φ h
  have hp := φ.parity_pullback lineCoord
  rw [h, parity_oddCoord] at hp
  have h₂ : (2 : ℝ) • oddCoord ⊤ = 0 := by
    rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hp
  have h0 := congrFun (congrArg Subtype.val ((smul_eq_zero.mp h₂).resolve_left two_ne_zero))
    ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩
  have h1 : ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ) = 0 := h0
  rw [ExteriorAlgebra.ι_eq_zero_iff] at h1
  simpa using congrFun h1 0

/-- Maps compose with morphisms and with smooth maps by composing the pullbacks. -/
theorem comp_push_spec : ∀ {S T : Supermanifold.{0}} (a : S.functions ⊤)
    (ha : (S.functions ⊤).parity a = a) (h : Supermanifold.Hom T S)
    (g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯),
    ((toLine a ha).comp h).pullback lineCoord = h.onGlobal a ∧
      ((toLine a ha).push g).pullback lineCoord = smoothEval a g := by
  intro S T a ha h g
  exact ⟨congrArg h.onGlobal.toAlgHom (smoothEval_lineCoord a), rfl⟩

/-- The projection, moved by an isometry, reads off the shifted time `a + t + η s θ`. -/
theorem translate_timeMap : ∀ {S T : Supermanifold.{0}} (g : LineIsometry (S.functions ⊤))
    (f : Supermanifold.Hom T S) (p : LinePoint (T.functions ⊤)),
    (((timeMap S lineCoord).translate g).onPoints f p).pullback lineCoord =
      f.onGlobal g.shift + p.time +
        f.onGlobal g.translation * (f.onGlobal g.sign * p.odd) := by
  intro S T g f p
  exact smoothEval_lineCoord _

/-- Translation is a right action of the group of isometries. -/
theorem translate_mul : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space X] [SecondCountableTopology X] {S : Supermanifold.{0}}
    (φ : LineMap I X S) (g h : LineIsometry (S.functions ⊤)),
    φ.translate (g * h) = (φ.translate g).translate h := by
  intro E _ _ H _ I X _ _ _ _ _ _ _ S φ g h
  refine LineMap.ext ?_
  funext T f p
  show φ.onPoints f (((g * h).map f.onGlobal).apply p) =
    φ.onPoints f ((g.map f.onGlobal).apply ((h.map f.onGlobal).apply p))
  rw [← LineIsometry.apply_mul]
  congr 2
  refine LineIsometry.ext ?_ (SuperCommAlgebra.OddIsometry.ext ?_ ?_) <;>
    simp [LineIsometry.map, LineIsometry.translation, LineIsometry.sign,
      SuperCommAlgebra.OddIsometry.map, map_add, map_mul]

/-- A base change is evaluated at the composite, and commutes with translation. -/
theorem comp_translate : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space X] [SecondCountableTopology X] {R S T : Supermanifold.{0}}
    (φ : LineMap I X S) (g : LineIsometry (S.functions ⊤)) (f : Supermanifold.Hom T S)
    (h : Supermanifold.Hom R T) (p : LinePoint (R.functions ⊤)),
    (φ.comp f).onPoints h p = φ.onPoints (f.comp h) p ∧
      ((φ.translate g).comp f).onPoints h p =
        ((φ.comp f).translate (g.map f.onGlobal)).onPoints h p := by
  intro E _ _ H _ I X _ _ _ _ _ _ _ R S T φ g f h p
  exact ⟨rfl, congrArg
    (fun k : LineIsometry (R.functions ⊤) => φ.onPoints (f.comp h) (k.apply p)) (LineMap.map_isometry g h f)⟩

/-- The maps of the line are natural: the projection at a pulled back point is the pullback. -/
theorem natural_spec : ∀ {R S T : Supermanifold.{0}} (φ : LineMap 𝓘(ℝ) ℝ S)
    (f : Supermanifold.Hom T S) (h : Supermanifold.Hom R T) (p : LinePoint (T.functions ⊤)),
    (φ.onPoints (f.comp h) (p.map h.onGlobal)).pullback lineCoord =
      h.onGlobal ((φ.onPoints f p).pullback lineCoord) := by
  intro R S T φ f h p
  rw [φ.natural]
  rfl

/-- Over the point the natural maps give back the maps `ℝ^{1|1} → ℝ`: the even functions on
`ℝ^{1|1}`, which are the smooth functions of time. -/
theorem existsUnique_eq_timeMap : ∀ φ : LineMap 𝓘(ℝ) ℝ pointSupermanifold,
    ∃! k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯, φ = timeMap pointSupermanifold k :=
  LineWitness.existsUnique_eq_timeMap

/-- Two different constant maps agree near no nonempty set. -/
theorem not_eqNear_constant : ¬ (ofBase (constant 𝓘(ℝ) oddPoint (0 : ℝ))).EqNear
    (ofBase (constant 𝓘(ℝ) oddPoint (1 : ℝ))) {q | q.2 = 0} :=
  LineWitness.not_eqNear_constant

/-- Only the germ at the set counts: a map may differ from a constant one away from `t = 0`. -/
theorem eqNear_and_ne : ∃ φ : LineMap 𝓘(ℝ) ℝ oddPoint,
    φ.EqNear (ofBase (constant 𝓘(ℝ) oddPoint (0 : ℝ))) {q | q.2 = 0} ∧
      φ ≠ ofBase (constant 𝓘(ℝ) oddPoint (0 : ℝ)) :=
  ⟨timeMap oddPoint (bumpAt 2),
    eqNear_timeMap (bumpAt 2) (U := Iio 1) isOpen_Iio
      (fun t ht => bumpAt_eq_zero (by
        rw [abs_of_nonpos (by linarith [Set.mem_Iio.mp ht])]; linarith [Set.mem_Iio.mp ht]))
      (fun q hq => by simp [show q.2 = 0 from hq]),
    timeMap_ne_constant (bumpAt 2) (r := 2) (by rw [bumpAt_self]; exact one_ne_zero)⟩

open FurtherTheory Published5.ComplexSupermanifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- The maps from a real supermanifold to a manifold are the morphisms of ringed spaces. -/
theorem exists_equiv_sheafMap (S : Supermanifold.{u}) :
    ∃ e : SheafMap I X S ≃ MapToManifold I X S, ∀ u, e u = u.toGlobal :=
  ⟨.ofBijective _ SheafMap.toGlobal_bijective, fun _ => rfl⟩

/-- The maps from a supermanifold with complex functions are the same as those of `CSManifold`. -/
theorem exists_equiv_smoothMap (M : CSManifold.{u}) :
    ∃ e : MapToManifold I X (forget M) ≃ M.SmoothMap I X, ∀ φ, (e φ).pullback = φ.pullback :=
  ⟨⟨fun φ => ⟨φ.pullback, φ.parity_pullback⟩, fun φ => ⟨φ.pullback, φ.parity_pullback⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

end

/-- The maps from a supermanifold with complex functions to a manifold are the morphisms to the
manifold with its smooth complex functions. -/
theorem exists_equiv_hom {p : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X]
    [T2Space X] [SecondCountableTopology X] (S : Supermanifold.{u} ℂ) :
    ∃ e : MapToManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) X S ≃
        Supermanifold.Hom S (forget (CSManifold.ofManifold p X)),
      ∀ φ f, (e φ).onGlobal (CSManifold.ofRealHom p X f) = φ.pullback f := by
  obtain ⟨M, rfl⟩ := exists_forget_eq S
  obtain ⟨e, he⟩ := exists_equiv_smoothMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (X := X) M
  let e' := Equiv.ofBijective _ (CSManifold.Hom.bijective_toSmoothMap (p := p) (X := X) (S := M))
  refine ⟨(e.trans e'.symm).trans (homEquiv M _), fun φ f => ?_⟩
  exact (DFunLike.congr_fun (congrArg (fun f => f.pullback) (e'.apply_symm_apply (e φ))) f).trans
    (DFunLike.congr_fun (he φ) f)

/-- A function with complex values on a supermanifold has the value `c` at the point `x`: for every
other number `d` the function `a - d` is invertible near `x`. -/
def HasComplexValue (S : Supermanifold.{u} ℂ) (a : S.functions ⊤) (x : S.space) (c : ℂ) : Prop :=
  ∀ d : ℂ, d ≠ c → ∃ V : Opens S.space, x ∈ V ∧
    IsUnit (S.restrict (le_top : V ≤ ⊤) (a - S.constants d))

theorem hasComplexValue_forget_iff (M : CSManifold.{u}) {a : M.functions ⊤} {x : M.space} {c : ℂ} :
    HasComplexValue (forget M) a x c ↔ M.HasValue a x c := by
  have e (V : Opens M.space) (d : ℂ) : M.restrict (le_top : V ≤ ⊤) (a - algebraMap ℂ _ d) =
      M.restrict le_top a - algebraMap ℂ (M.functions V) d :=
    (map_sub (M.restrict (le_top : V ≤ ⊤)).toAlgHom a _).trans
      (congrArg (_ - ·) ((M.restrict (le_top : V ≤ ⊤)).commutes d))
  exact forall₂_congr fun d _ => exists_congr fun V =>
    ⟨fun h => ⟨le_top, h.1, e V d ▸ h.2⟩, fun ⟨_, h⟩ => ⟨h.1, (e V d).symm ▸ h.2⟩⟩

/-- **Reduced parts are real.**  The maps from a supermanifold with complex functions to an open set
`W` of `ℝ^p` are the tuples of even functions whose values are real and form points of `W`. -/
theorem existsUnique_pullback_iff {p : ℕ} (S : Supermanifold.{0} ℂ)
    (W : Opens (EuclideanSpace ℝ (Fin p))) (a : Fin p → S.functions ⊤) :
    (∃! φ : MapToManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) W S,
        ∀ i, φ.pullback (CSManifold.realCoord i) = a i) ↔
      (∀ i, (S.functions ⊤).parity (a i) = a i) ∧
        ∀ x, ∃ b ∈ W, ∀ i, HasComplexValue S (a i) x (b i : ℝ) := by
  obtain ⟨M, rfl⟩ := exists_forget_eq S
  obtain ⟨e, he⟩ := exists_equiv_smoothMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (X := W) M
  have he' φ i : (e φ).pullback (CSManifold.realCoord i) = φ.pullback (CSManifold.realCoord i) :=
    DFunLike.congr_fun (he φ) _
  constructor
  · rintro ⟨φ, hφ, -⟩
    refine ⟨fun i => hφ i ▸ φ.parity_pullback _, fun x => ?_⟩
    obtain ⟨y, hy, -⟩ := (e φ).existsUnique_point x
    exact ⟨y.1, y.2, fun i => (hasComplexValue_forget_iff M).2
      (((he' φ i).trans (hφ i)) ▸ hy (CSManifold.realCoord i))⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨f, hf⟩ := CSManifold.exists_smoothMap_equiv M W
    obtain ⟨h, ⟨hh, -⟩, -⟩ := CSManifold.existsUnique_hom M (W := W) a Fin.elim0 ha
      (fun j => j.elim0) fun x => (hb x).imp fun b hb =>
        ⟨hb.1, fun i => (hasComplexValue_forget_iff M).1 (hb.2 i)⟩
    have hs i : (f.symm h).pullback (CSManifold.realCoord i) = a i := by
      rw [← hf, f.apply_symm_apply, hh]
    refine ⟨e.symm (f.symm h), fun i => (he' _ i).symm.trans ?_, fun φ hφ => ?_⟩
    · rw [e.apply_symm_apply]
      exact hs i
    · exact (e.eq_symm_apply).2 (CSManifold.SmoothMap.ext_realCoord fun i =>
        ((he' φ i).trans (hφ i)).trans (hs i).symm)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- No map from a supermanifold with complex functions pulls a real function back to the constant
`i`. -/
theorem pullback_ne_I (S : Supermanifold.{u} ℂ) (x : S.space) (φ : MapToManifold I X S) (f) :
    φ.pullback f ≠ S.constants Complex.I := by
  obtain ⟨M, rfl⟩ := exists_forget_eq S
  obtain ⟨e, he⟩ := exists_equiv_smoothMap (I := I) (X := X) M
  intro h
  obtain ⟨y, hy, -⟩ := (e φ).existsUnique_point x
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  have h₁ : M.HasValue (algebraMap ℂ (M.functions ⊤) Complex.I) x ((f y : ℝ) : ℂ) :=
    ((DFunLike.congr_fun (he φ) f).trans h) ▸ hy f
  rw [CSManifold.hasValue_iff (U := ⊤) t ht trivial, AlgHom.commutes, AlgHom.commutes] at h₁
  simpa using congrArg Complex.im h₁

end

/-- Nilpotent parts may be complex: a map from `ℝ^{0|2}` to the line is given by `i θ₀ θ₁`. -/
theorem exists_pullback_nilpotent :
    ∃ φ : MapToManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
        (forget (CSManifold.superDomain 0 2 ⊤)), φ.pullback (CSManifold.realCoord 0) =
      (Complex.I • (CSManifold.oddCoord 0 * CSManifold.oddCoord 1) :
        (CSManifold.superDomain 0 2 ⊤).functions ⊤) := by
  let a : (CSManifold.superDomain 0 2 ⊤).functions ⊤ :=
    Complex.I • (CSManifold.oddCoord 0 * CSManifold.oddCoord 1)
  have ha : ((CSManifold.superDomain 0 2 ⊤).functions ⊤).parity a = a := by
    rw [ComplexSuperalgebra.parity_smul, map_mul, CSManifold.parity_oddCoord,
      CSManifold.parity_oddCoord, neg_mul_neg]
  have h₀ : ∀ x, (CSManifold.superDomain 0 2 ⊤).HasValue a x 0 :=
    fun x => (CSManifold.hasValue_superDomain_iff (V := ⊤) trivial).2 (by
      change ExteriorAlgebra.algebraMapInv (Complex.I •
        (ExteriorAlgebra.ι ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) *
          ExteriorAlgebra.ι ℂ (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ))) = 0
      simp [ExteriorAlgebra.algebraMapInv])
  obtain ⟨φ, hφ, -⟩ := (existsUnique_pullback_iff (forget (CSManifold.superDomain 0 2 ⊤)) ⊤
    fun _ => a).2 ⟨fun _ => ha, fun x => ⟨0, trivial, fun _ => (hasComplexValue_forget_iff _).2
      (by simpa using h₀ x)⟩⟩
  exact ⟨φ, hφ 0⟩

end Supermanifold.MapSanity

namespace Supplements.MapSanity

open Supermanifold Supermanifold.LineWitness

/-- The endomorphisms of `ℝ^{0|2}` move its maps to the line, although it has only one point. -/
theorem exists_comp_ne :
    ∃ (r : Supermanifold.Hom (superDomain 0 2 ⊤) (superDomain 0 2 ⊤))
      (φ : MapToManifold 𝓘(ℝ) ℝ (superDomain 0 2 ⊤)), φ.comp r ≠ φ := by
  let a : (superDomain 0 2 ⊤).functions ⊤ := oddCoordinate 0 * oddCoordinate 1
  have ha : ((superDomain 0 2 ⊤).functions ⊤).parity a = a := by
    rw [map_mul, parity_oddCoordinate, parity_oddCoordinate, neg_mul_neg]
  let r : Supermanifold.Hom (superDomain 0 2 ⊤) (superDomain 0 2 ⊤) :=
    toDomain (fun i => i.elim0) 0 (fun i => i.elim0) (fun _ => by simp)
      fun _ => ⟨0, trivial, fun i => i.elim0⟩
  have hr : r.onGlobal a = 0 := (map_mul r.onGlobal.toAlgHom _ _).trans
    ((congrArg (· * _) (toDomain_oddCoordinate _ _ _ _ _ 0)).trans (zero_mul _))
  refine ⟨r, toLine a ha, fun h => ?_⟩
  have h₀ : r.onGlobal (smoothEval a lineCoord) = smoothEval a lineCoord :=
    congrArg (fun ψ => ψ.pullback lineCoord) h
  rw [smoothEval_lineCoord, hr] at h₀
  have h₁ : 0 = ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 2 → ℝ) *
      ExteriorAlgebra.ι ℝ (Pi.single 1 1) :=
    congrFun (congrArg Subtype.val h₀) ⟨0, ⟨0, trivial⟩, trivial, rfl⟩
  have h₂ := congrArg (CliffordAlgebra.contractLeft (LinearMap.proj 0)) h₁
  rw [map_zero, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι] at h₂
  have h₃ : ExteriorAlgebra.ι ℝ (Pi.single 1 1 : Fin 2 → ℝ) = 0 := by simpa using h₂.symm
  simpa using congrFun ((ExteriorAlgebra.ι_eq_zero_iff _).1 h₃) 1

end Supplements.MapSanity

end Tests

end
