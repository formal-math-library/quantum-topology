import Canon.Topology.ThreeManifold.Framing
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Basic

open Bundle CategoryTheory Opposite Simplicial Topology Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold.FramingSanity

/-- The constant singular `k`-simplex at `x`. -/
def constSimplex (X : TopCat.{u}) (k : ℕ) (x : X) : (TopCat.toSSet.obj X) _⦋k⦌ :=
  (X.toSSetObjEquiv (op ⦋k⦌)).symm (ContinuousMap.const _ x)

/-- Every face of a constant simplex is the constant simplex. -/
theorem δ_constSimplex (X : TopCat.{u}) (k : ℕ) (i : Fin (k + 2)) (x : X) :
    (TopCat.toSSet.obj X).δ i (constSimplex X (k + 1) x) = constSimplex X k x := by
  apply (X.toSSetObjEquiv (op ⦋k⦌)).injective
  ext p
  rfl

/-- `∂(const₂) = const₁` (faces `+ - +`): a constant 2-simplex is not a cycle. -/
theorem realSingularBoundary_constSimplex_two (X : TopCat.{u}) (x : X) :
    X.realSingularBoundary 1 (Finsupp.single (constSimplex X 2 x) 1) =
      Finsupp.single (constSimplex X 1 x) 1 := by
  simp only [TopCat.realSingularBoundary, Finsupp.linearCombination_single, one_smul,
    δ_constSimplex]
  rw [← Finset.sum_smul]
  have h : ∑ i : Fin (1 + 2), (-1 : ℝ) ^ (i : ℕ) = 1 := by norm_num [Fin.sum_univ_succ]
  rw [h, one_smul]

/-- Pushing chains forward along the identity is the identity. -/
theorem pushRealChain_id (X : TopCat.{u}) (n : ℕ) (c : X.RealSingularChain n) :
    TopCat.pushRealChain (𝟙 X) n c = c := by
  simp only [TopCat.pushRealChain, CategoryTheory.Functor.map_id, CategoryTheory.NatTrans.id_app,
    Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_id

/-- The free real vector space functor. -/
def freeR : Type u ⥤ ModuleCat.{u} ℝ where
  obj S := ModuleCat.of ℝ (S →₀ ℝ)
  map {_ _} f := ModuleCat.ofHom (Finsupp.lmapDomain ℝ ℝ (f : _ → _))

/-- The face-map differential of `toSSet.obj X ⋙ freeR`, unfolded. -/
theorem objD_apply (X : TopCat.{u}) (n : ℕ)
    (c : (TopCat.toSSet.obj X ⋙ freeR).obj (op (SimplexCategory.mk (n + 1)))) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (TopCat.toSSet.obj X ⋙ freeR) n).hom c =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (SimplicialObject.δ (TopCat.toSSet.obj X ⋙ freeR) i).hom c := by
  simp [AlgebraicTopology.AlternatingFaceMapComplex.objD]

/-- The real singular boundary is the alternating face-map differential. -/
theorem boundary_eq_objD (X : TopCat.{u}) (n : ℕ) :
    X.realSingularBoundary n =
      (AlgebraicTopology.AlternatingFaceMapComplex.objD (TopCat.toSSet.obj X ⋙ freeR) n).hom := by
  apply Finsupp.lhom_ext
  intro τ a
  refine Eq.trans ?_ (objD_apply X n (Finsupp.single τ a)).symm
  change _ = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ) •
    Finsupp.mapDomain (fun σ => (TopCat.toSSet.obj X).δ i σ) (Finsupp.single τ a) :
      (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n)) →₀ ℝ)
  simp [TopCat.realSingularBoundary, Finsupp.linearCombination_single, Finset.smul_sum,
    Finsupp.smul_single, Finsupp.mapDomain_single, SimplicialObject.δ, zsmul_eq_mul, mul_comm]

/-- `∂ ∘ ∂ = 0`. -/
theorem boundary_boundary (X : TopCat.{u}) (n : ℕ) (c : X.RealSingularChain (n + 2)) :
    X.realSingularBoundary n (X.realSingularBoundary (n + 1) c) = 0 := by
  have h := AlgebraicTopology.AlternatingFaceMapComplex.d_squared (TopCat.toSSet.obj X ⋙ freeR) n
  rw [boundary_eq_objD, boundary_eq_objD]
  exact congrArg (fun f => (ModuleCat.Hom.hom f) c) h

/-- An injective map is injective on singular simplices. -/
theorem simplexMap_injective {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map f).app (op ⦋n⦌)) := by
  intro σ τ h
  apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
  ext p
  exact hf (congrArg (fun σ ↦ Y.toSSetObjEquiv _ σ p) h)

/-- A sheet-mixed chain `t c + (1 - t) r_* c`, with `c` supported in `S`, `r` injective and
moving `S` off itself and `t ≠ 1`, is supported in `S` only if `c = 0`. -/
theorem eq_zero_of_mix_mem_chainsIn {X : TopCat.{u}} {n : ℕ} {S : Set X} (r : X ⟶ X)
    (hr : Function.Injective r) (hS : Set.MapsTo r S Sᶜ) {c : X.RealSingularChain n}
    (hc : c ∈ X.chainsIn S n) {t : ℝ} (ht : t ≠ 1)
    (h : t • c + (1 - t) • TopCat.pushRealChain r n c ∈ X.chainsIn S n) : c = 0 := by
  have hc' := (Finsupp.mem_supported ℝ _).1 hc
  have h' := (Finsupp.mem_supported ℝ _).1 h
  ext σ
  by_contra hσ
  have hin : Set.range (X.toSSetObjEquiv _ σ) ⊆ S := hc' (Finsupp.mem_support_iff.2 hσ)
  have hout : ¬ Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.map r).app (op ⦋n⦌) σ)) ⊆ S := by
    intro hsub
    obtain ⟨p⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) :=
      ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩
    exact hS (hin ⟨p, rfl⟩) (hsub ⟨p, rfl⟩)
  have h1 : c ((TopCat.toSSet.map r).app (op ⦋n⦌) σ) = 0 :=
    Finsupp.notMem_support_iff.1 fun hm ↦ hout (hc' hm)
  have h2 : TopCat.pushRealChain r n c ((TopCat.toSSet.map r).app (op ⦋n⦌) σ) = c σ :=
    Finsupp.mapDomain_apply (simplexMap_injective r hr n) c σ
  have h3 : (t • c + (1 - t) • TopCat.pushRealChain r n c)
      ((TopCat.toSSet.map r).app (op ⦋n⦌) σ) = 0 :=
    Finsupp.notMem_support_iff.1 fun hm ↦ hout (h' hm)
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h1, h2, smul_eq_mul,
    smul_eq_mul, mul_zero, zero_add] at h3
  exact hσ ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 ht.symm))

/-- Right multiplication by `g` on a principal `GL_n(ℝ)`-bundle, as a map of `TopCat`. -/
def rightMul {n : ℕ} {B : Type u} [TopologicalSpace B] (P : PrincipalBundle.{u} (GL (Fin n) ℝ) B)
    (g : GL (Fin n) ℝ) : TopCat.of P.E ⟶ TopCat.of P.E :=
  TopCat.ofHom ⟨(MulOpposite.op g • ·), continuous_const_smul _⟩

/-- Right multiplication is injective. -/
theorem rightMul_injective {n : ℕ} {B : Type u} [TopologicalSpace B]
    (P : PrincipalBundle.{u} (GL (Fin n) ℝ) B) (g : GL (Fin n) ℝ) :
    Function.Injective (rightMul P g) :=
  MulAction.injective (MulOpposite.op g)

section Node1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every framing is equivalent to itself (constant path at `1 ∈ GL₂ₙ`). Fails if `transition s s`
is not the identity (a transition recording `t` alone rather than `s⁻¹t`), or if the path is
required to end anywhere other than `diag(s⁻¹t, s⁻¹t)`.
Catalogue: qt-def-framing-of-a-manifold-2. -/
theorem framing_diagIsotopic_refl (s : TangentFraming I M) : s.DiagIsotopic s := by
  refine ⟨fun x ↦ ?_, ContinuousMap.const _ 1, fun _ ↦ isUnit_one, fun _ ↦ rfl, fun x ↦ ?_,
    fun _ _ _ ↦ rfl⟩ <;>
  simp [TangentFraming.transition]

/-- Equivalent framings agree on `∂M` (the isotopy is rel boundary). Fails if the rel-boundary
clause is dropped, since then any framing joined to `s` in `GL⁺₂ₙ` would be equivalent.
Catalogue: qt-def-framing-of-a-manifold-2. -/
theorem framing_frame_eq_of_diagIsotopic {s t : TangentFraming I M} (h : s.DiagIsotopic t)
    {x : M} (hx : x ∈ I.boundary M) : s.frame x = t.frame x := by
  obtain ⟨-, K, -, -, h1, hb⟩ := h
  have h2 := (h1 x).symm.trans (hb 1 x hx)
  have hA : s.transition t x = 1 := by
    ext i j
    have := congrFun (congrFun h2 (.inl i)) (.inl j)
    simpa [Matrix.one_apply] using this
  have hg : (t.frame x).trans (s.frame x).symm = LinearEquiv.refl ℝ _ := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.toMatrix'.injective
    simpa [TangentFraming.transition] using hA
  ext v
  have := congrArg (fun e ↦ s.frame x (e v)) hg
  exact (by simpa using this : t.frame x v = s.frame x v).symm

/-- Agreement with `Bundle.Framing`: the frame at `x` inverts the fibre map of the
trivialisation (read in `ℝⁿ`). Fails for a frame with a sign or normalisation twist.
Catalogue: qt-def-framing-of-a-manifold-2. -/
theorem framing_toTrivialization_frame (s : TangentFraming I M) (x : M)
    (v : Fin (Module.finrank ℝ E) → ℝ) :
    s.toTrivialization ⟨x, s.frame x v⟩ = (x, (FrameBundle.modelEquiv E rfl).symm v) := by
  have := s.isLinear
  have hx : x ∈ s.toTrivialization.baseSet := s.baseSet_eq_univ ▸ Set.mem_univ x
  simp [TangentFraming.frame, Trivialization.apply_mk_symm _ hx]

/-- Degenerate case: on the empty manifold all framings are equivalent (the isotopy conditions
are vacuous). Fails if the equivalence imposes a condition not indexed by points of `M`.
Catalogue: qt-def-framing-of-a-manifold-2. -/
theorem framingClass_subsingleton [IsEmpty M] : Subsingleton (TangentFraming.Class I M) :=
  ⟨fun x y ↦ Quot.inductionOn x fun _ ↦ Quot.inductionOn y fun _ ↦ Quot.sound
    ⟨fun x ↦ isEmptyElim x, ContinuousMap.const _ 1, fun _ ↦ isUnit_one, fun x ↦ isEmptyElim x,
      fun x ↦ isEmptyElim x, fun _ x ↦ isEmptyElim x⟩⟩

/-- Equivalent framings induce the same orientation: on a nonempty `M` (here a point `x`), if
`det(s⁻¹t) < 0` at `x` then `s` and `t` are not equivalent. Fails if the same-orientation clause
is dropped: on a closed `M`, `t = s ∘ r` for a constant reflection `r` would then be
equivalent to `s`, since `diag(r, r)` lies in the connected `GL⁺₂ₙ`.
Catalogue: qt-def-framing-of-a-manifold-2. -/
theorem framing_not_diagIsotopic_of_det_neg {s t : TangentFraming I M} (x : M)
    (hx : (s.transition t x).det < 0) : ¬ s.DiagIsotopic t :=
  fun h ↦ (h.1 x).not_gt hx

end Node1

section OrientedSheetInhabitant

/-- The trivialization `id : ℝ³ × GL₃(ℝ) → ℝ³ × GL₃(ℝ)` over all of `ℝ³`. -/
def prodTrivialization :
    Trivialization (GL (Fin 3) ℝ)
      (Prod.fst : EuclideanSpace ℝ (Fin 3) × GL (Fin 3) ℝ → EuclideanSpace ℝ (Fin 3)) where
  toOpenPartialHomeomorph := (Homeomorph.refl _).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The right action `(x, h) · g = (x, h g)` of `GL₃(ℝ)` on `ℝ³ × GL₃(ℝ)`. -/
local instance rightAction :
    MulAction (GL (Fin 3) ℝ)ᵐᵒᵖ (EuclideanSpace ℝ (Fin 3) × GL (Fin 3) ℝ) where
  smul g p := (p.1, p.2 * g.unop)
  one_smul p := Prod.ext rfl (mul_one p.2)
  mul_smul g h p := Prod.ext rfl (mul_assoc p.2 h.unop g.unop).symm

/-- The frame bundle of `ℝ³`: the trivial principal `GL₃(ℝ)`-bundle `ℝ³ × GL₃(ℝ) → ℝ³`. -/
def frameBundleR3 : PrincipalBundle.{0} (GL (Fin 3) ℝ) (EuclideanSpace ℝ (Fin 3)) where
  E := EuclideanSpace ℝ (Fin 3) × GL (Fin 3) ℝ
  continuousSMul := ⟨continuous_snd.fst.prodMk (continuous_snd.snd.mul
    (MulOpposite.continuous_unop.comp continuous_fst))⟩
  proj := Prod.fst
  proj_smul _ _ := rfl
  exists_trivialization _ := ⟨prodTrivialization, Set.mem_univ _, fun _ _ _ ↦ rfl⟩

/-- The determinant of the frame, `(x, h) ↦ det h`. -/
def frameDet (p : EuclideanSpace ℝ (Fin 3) × GL (Fin 3) ℝ) : ℝ :=
  ((p.2 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).det

theorem continuous_frameDet : Continuous frameDet :=
  continuous_id.matrix_det.comp (Units.continuous_val.comp continuous_snd)

end OrientedSheetInhabitant

section Inhabitants

/-- The empty 3-manifold with boundary (helper instance for the degenerate witnesses). -/
instance emptyChartedSpace₃ : ChartedSpace (EuclideanHalfSpace 3) PEmpty.{1} :=
  ChartedSpace.empty _ _

/-- The empty surface (helper instance for the degenerate witnesses). -/
instance emptyChartedSpace₂ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) PEmpty.{1} :=
  ChartedSpace.empty _ _

end Inhabitants

section FundamentalCycleSign

/-- A face of a singular simplex, evaluated: `(dᵢ τ)(z) = τ(δⁱ z)`. -/
theorem toSSetObjEquiv_δ_eval {X : TopCat.{u}} {n : ℕ} (τ : (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (i : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i τ) z =
      X.toSSetObjEquiv _ τ (stdSimplex.map i.succAbove z) :=
  rfl

/-- The unit interval as a singular 1-simplex, `t ↦ t₁`. -/
def intervalSimplex : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋1⦌ :=
  ((TopCat.of unitInterval).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- `intervalSimplex` is `stdSimplexHomeomorphUnitInterval`. -/
theorem intervalSimplex_apply (t : stdSimplex ℝ (Fin 2)) :
    (TopCat.of unitInterval).toSSetObjEquiv _ intervalSimplex t =
      stdSimplexHomeomorphUnitInterval t := by
  simp [intervalSimplex]

/-- `intervalSimplex` is injective. -/
theorem intervalSimplex_injective :
    Function.Injective ((TopCat.of unitInterval).toSSetObjEquiv _ intervalSimplex) := by
  intro s t h
  rw [intervalSimplex_apply, intervalSimplex_apply] at h
  exact stdSimplexHomeomorphUnitInterval.injective h

/-- `intervalSimplex` is onto the interval. -/
theorem intervalSimplex_range :
    Set.range ((TopCat.of unitInterval).toSSetObjEquiv _ intervalSimplex) = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ⟨stdSimplexHomeomorphUnitInterval.symm p, ?_⟩
  rw [intervalSimplex_apply, Homeomorph.apply_symm_apply]

/-- The face `d₀` of `intervalSimplex` is the end point `1`. -/
theorem intervalSimplex_δ_zero (z : stdSimplex ℝ (Fin 1)) :
    (TopCat.of unitInterval).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of unitInterval)).δ 0 intervalSimplex) z = 1 := by
  rw [toSSetObjEquiv_δ_eval]
  obtain rfl : z = stdSimplex.vertex 0 := Subsingleton.elim _ _
  rw [stdSimplex.map_vertex, intervalSimplex_apply]
  exact stdSimplexHomeomorphUnitInterval_one

/-- The face `d₁` of `intervalSimplex` is the end point `0`. -/
theorem intervalSimplex_δ_one (z : stdSimplex ℝ (Fin 1)) :
    (TopCat.of unitInterval).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of unitInterval)).δ 1 intervalSimplex) z = 0 := by
  rw [toSSetObjEquiv_δ_eval]
  obtain rfl : z = stdSimplex.vertex 0 := Subsingleton.elim _ _
  rw [stdSimplex.map_vertex, intervalSimplex_apply]
  exact stdSimplexHomeomorphUnitInterval_zero

/-- `intervalSimplex` is a relative cycle of `([0, 1], {0, 1})`. -/
theorem intervalSimplex_mem_relativeCycles :
    Finsupp.single intervalSimplex (1 : ℝ) ∈ (TopCat.of unitInterval).relativeCycles {0, 1} 1 := by
  simp only [TopCat.relativeCycles, Submodule.mem_comap, TopCat.realSingularBoundary,
    Finsupp.linearCombination_single, one_smul]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine Finsupp.single_mem_supported ℝ _ ?_
  rintro _ ⟨z, rfl⟩
  fin_cases i
  · exact Or.inr (intervalSimplex_δ_zero z)
  · exact Or.inl (intervalSimplex_δ_one z)

/-- The mid point `1/2` is not an end point of the interval. -/
theorem half_not_mem_zero_one :
    (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∉ ({0, 1} : Set unitInterval) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor <;> intro h <;> have := congrArg Subtype.val h <;> norm_num at this

/-- The crossing number of a 1-chain of the interval through the level `x₀`: the coboundary of
the indicator of `(x₀, 1]`, summed over the chain. -/
def levelCrossing (x₀ : ℝ) : (TopCat.of unitInterval).RealSingularChain 1 →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ fun v : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋0⦌ =>
      if x₀ < ((TopCat.of unitInterval).toSSetObjEquiv _ v (stdSimplex.vertex 0) : ℝ) then
        (1 : ℝ) else 0) ∘ₗ
    (TopCat.of unitInterval).realSingularBoundary 0

/-- `levelCrossing` on one simplex. -/
theorem levelCrossing_single (x₀ : ℝ) (τ : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋1⦌)
    (a : ℝ) :
    levelCrossing x₀ (Finsupp.single τ a) =
      a * ((if x₀ < ((TopCat.of unitInterval).toSSetObjEquiv _ ((TopCat.toSSet.obj _).δ 0 τ)
          (stdSimplex.vertex 0) : ℝ) then 1 else 0) -
        (if x₀ < ((TopCat.of unitInterval).toSSetObjEquiv _ ((TopCat.toSSet.obj _).δ 1 τ)
          (stdSimplex.vertex 0) : ℝ) then 1 else 0)) := by
  simp [levelCrossing, TopCat.realSingularBoundary, Finsupp.linearCombination_single,
    Fin.sum_univ_two]
  split_ifs <;> ring

/-- `levelCrossing` kills boundaries. -/
theorem levelCrossing_boundary (x₀ : ℝ) (c : (TopCat.of unitInterval).RealSingularChain 2) :
    levelCrossing x₀ ((TopCat.of unitInterval).realSingularBoundary 1 c) = 0 := by
  simp [levelCrossing, Manifold.FramingSanity.boundary_boundary]

/-- `levelCrossing x` kills the chains of `[0, 1] ∖ x`: a simplex missing `x` stays on one side of
it (intermediate values). -/
theorem levelCrossing_chainsIn (x : unitInterval)
    (c : (TopCat.of unitInterval).RealSingularChain 1)
    (hc : c ∈ (TopCat.of unitInterval).chainsIn {x}ᶜ 1) : levelCrossing x c = 0 := by
  suffices h : (TopCat.of unitInterval).chainsIn {x}ᶜ 1 ≤ LinearMap.ker (levelCrossing x) from
    h hc
  rw [TopCat.chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨τ, hτ, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, levelCrossing_single, one_mul, sub_eq_zero]
  have hpre : _root_.IsPreconnected (Subtype.val '' Set.range
      ((TopCat.of unitInterval).toSSetObjEquiv _ τ)) :=
    (isPreconnected_range ((TopCat.of unitInterval).toSSetObjEquiv _ τ).continuous).image _
      continuous_subtype_val.continuousOn
  have ha : ((TopCat.of unitInterval).toSSetObjEquiv _ ((TopCat.toSSet.obj _).δ 0 τ)
      (stdSimplex.vertex 0) : ℝ) ∈
        Subtype.val '' Set.range ((TopCat.of unitInterval).toSSetObjEquiv _ τ) :=
    ⟨_, ⟨_, rfl⟩, rfl⟩
  have hb : ((TopCat.of unitInterval).toSSetObjEquiv _ ((TopCat.toSSet.obj _).δ 1 τ)
      (stdSimplex.vertex 0) : ℝ) ∈
        Subtype.val '' Set.range ((TopCat.of unitInterval).toSSetObjEquiv _ τ) :=
    ⟨_, ⟨_, rfl⟩, rfl⟩
  have key : (x : ℝ) ∉ Subtype.val '' Set.range ((TopCat.of unitInterval).toSSetObjEquiv _ τ) := by
    rintro ⟨p, hp, hpx⟩
    exact hτ hp (Subtype.ext hpx)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hpre.Icc_subset hb ha ⟨not_lt.1 h2, h1.le⟩) key
  · exact absurd (hpre.Icc_subset ha hb ⟨not_lt.1 h1, h2.le⟩) key
  · rfl

/-- `levelCrossing x` kills the relative boundaries of `([0, 1], [0, 1] ∖ x)`. -/
theorem levelCrossing_relativeBoundaries (x : unitInterval)
    (c : (TopCat.of unitInterval).RealSingularChain 1)
    (hc : c ∈ (TopCat.of unitInterval).relativeBoundaries {x}ᶜ 1) : levelCrossing x c = 0 := by
  obtain ⟨y, ⟨d, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add, levelCrossing_boundary, levelCrossing_chainsIn x z hz, add_zero]

end FundamentalCycleSign

section SheetBoundary

/-- The image of a singular simplex is nonempty. -/
theorem range_simplex_nonempty {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (Set.range (X.toSSetObjEquiv _ σ)).Nonempty :=
  ⟨_, ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩, rfl⟩⟩

/-- A singular simplex lies in a clopen set or in its complement. -/
theorem range_subset_or_of_isClopen {X : TopCat.{u}} {n : ℕ} {S : Set X} (hS : IsClopen S)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    Set.range (X.toSSetObjEquiv _ σ) ⊆ S ∨ Set.range (X.toSSetObjEquiv _ σ) ⊆ Sᶜ := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have hc := isPreconnected_range (X.toSSetObjEquiv _ σ).continuous
  by_cases h : (Set.range (X.toSSetObjEquiv _ σ) ∩ S).Nonempty
  · exact Or.inl (hc.subset_isClopen hS h)
  · exact Or.inr fun y hy hyS => h ⟨y, hy, hyS⟩

/-- The boundary of a chain supported in `A` is supported in `A`. -/
theorem realSingularBoundary_mem_chainsIn {X : TopCat.{u}} {n : ℕ} {A : Set X}
    {b : X.RealSingularChain (n + 1)} (hb : b ∈ X.chainsIn A (n + 1)) :
    X.realSingularBoundary n b ∈ X.chainsIn A n := by
  have key : X.chainsIn A (n + 1) ≤ (X.chainsIn A n).comap (X.realSingularBoundary n) := by
    rw [TopCat.chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, TopCat.realSingularBoundary,
      Finsupp.linearCombination_single, one_smul]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported ℝ 1 ?_
    rintro _ ⟨z, rfl⟩
    exact hσ ⟨stdSimplex.map i.succAbove z, rfl⟩
  exact key hb

/-- A chain supported in a clopen set `S` that bounds in `X` is the boundary of a chain supported
in `S`. -/
theorem exists_mem_chainsIn_boundary_eq_of_isClopen {X : TopCat.{u}} {n : ℕ} {S : Set X}
    (hS : IsClopen S) {c : X.RealSingularChain n} (hc : c ∈ X.chainsIn S n)
    (hb : c ∈ LinearMap.range (X.realSingularBoundary n)) :
    ∃ b ∈ X.chainsIn S (n + 1), X.realSingularBoundary n b = c := by
  obtain ⟨b, rfl⟩ := hb
  have hU : b ∈ X.chainsIn S (n + 1) ⊔ X.chainsIn Sᶜ (n + 1) := by
    rw [TopCat.chainsIn, TopCat.chainsIn, ← Finsupp.supported_union]
    exact (Finsupp.mem_supported ℝ b).2 fun σ _ => range_subset_or_of_isClopen hS σ
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.1 hU
  have hin : X.realSingularBoundary n b₂ ∈ X.chainsIn S n := by
    have := Submodule.sub_mem _ hc (realSingularBoundary_mem_chainsIn hb₁)
    rwa [map_add, add_sub_cancel_left] at this
  have hS' := (Finsupp.mem_supported ℝ _).1 hin
  have hSc := (Finsupp.mem_supported ℝ _).1 (realSingularBoundary_mem_chainsIn hb₂)
  have h₂ : X.realSingularBoundary n b₂ = 0 := by
    ext τ
    refine Finsupp.notMem_support_iff.1 fun hτ => ?_
    obtain ⟨y, hy⟩ := range_simplex_nonempty τ
    exact hSc hτ hy (hS' hτ hy)
  exact ⟨b₁, hb₁, by rw [map_add, h₂, add_zero]⟩

/-- The reflection `-1` of `ℝ³` has negative determinant. -/
theorem det_neg_one_GL3 : ((-1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).det < 0 := by
  rw [Units.val_neg, Units.val_one, Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
  norm_num

/-- Two frames of `F(TY ⊕ ε)` over one point differ by an element of `GL(3, ℝ)`. -/
theorem stabFrameBundle_exists_smul_eq {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    {p q : (stabFrameBundle Y).E}
    (hpq : (stabFrameBundle Y).proj q = (stabFrameBundle Y).proj p) :
    ∃ h : GL (Fin 3) ℝ, p = MulOpposite.op h • q := by
  obtain ⟨y, f⟩ := p
  obtain ⟨y', f'⟩ := q
  change y' = y at hpq
  subst hpq
  refine ⟨FrameBundle.toGL 3 (f.trans f'.symm), ?_⟩
  change _ = (⟨y', ((FrameBundle.toGL 3).symm (FrameBundle.toGL 3 (f.trans f'.symm))).trans f'⟩ :
    (stabFrameBundle Y).E)
  congr 1
  refine LinearEquiv.ext fun v => ?_
  rw [MulEquiv.symm_apply_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

end SheetBoundary

end Manifold.FramingSanity
