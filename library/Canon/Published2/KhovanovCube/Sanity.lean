import Canon.HeegaardFloer.Hat.Sanity
import Canon.Khovanov.Reduced.Sanity
import Canon.Published2.KhovanovCube
import Canon.Published2.ReducedCube.Sanity

/-!
# Tests of cube complexes and of the cube of a branched double cover

The reduced Khovanov modules of the vertices, with the edge maps, are a cube complex, whose homology
is the reduced Khovanov homology.  So a diagram has a Khovanov cube for every space whose hat
Heegaard Floer homology is its reduced Khovanov homology: for two diagrams of the unknot this is the
three-sphere, its own branched double cover.  Only compact spaces have a Khovanov cube.  In every
cube complex the edge maps of a square anticommute.
-/

namespace Published2.KhovanovCubeTest

open Diagram KhovanovB HeegaardFloer ReducedCube KhovanovCube LinkPoly.HomflyExample

section Khovanov

variable (D : PD) (p : D.Edge)

/-- The edge maps vanish unless the second vertex is above the first. -/
theorem edgeMap_eq_zero {I J : Fin D.numCrossings → Bool} (h : ¬I < J) :
    ReducedCube.edgeMap (ZMod 2) D p I J = 0 := by
  refine LinearMap.ext fun f => funext fun ℓ' => ?_
  refine (ReducedCubeTest.edgeMap_apply (ZMod 2) D p I J f ℓ').trans
    (Finset.sum_eq_zero fun ℓ _ => ?_)
  rw [Finset.sum_eq_zero, Int.cast_zero, mul_zero]
  intro c _
  by_contra h0
  obtain ⟨h1, h2⟩ := edgeIncidence_ne_zero h0
  refine h (lt_of_le_of_ne (fun k => ?_) fun h3 => ?_)
  · change I k ≤ J k
    rw [show J = Function.update I c true from h2]
    rcases eq_or_ne k c with rfl | hk
    · rw [Function.update_self]; exact le_top
    · rw [Function.update_of_ne hk]
  · have h4 := congrFun (show J = Function.update I c true from h2) c
    rw [Function.update_self, ← h3, show I c = false from h1] at h4
    exact Bool.false_ne_true h4

/-- The sum of the modules of the vertices is the module of the reduced chains. -/
def total : (∀ I, VertexModule (ZMod 2) D p I) ≃ₗ[ZMod 2] (ReducedState D p → ZMod 2) where
  toFun g x := g x.1.state ⟨x.1.label, x.2⟩
  invFun f I ℓ := f ⟨⟨I, ℓ.1⟩, ℓ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reduced Khovanov differential is the sum of the edge maps. -/
theorem reducedDifferential_total (g : ∀ I, VertexModule (ZMod 2) D p I) :
    reducedDifferential (ZMod 2) D p (total D p g) =
      total D p fun J => ∑ I, ReducedCube.edgeMap (ZMod 2) D p I J (g I) := by
  funext x
  refine (ReducedCubeTest.reducedDifferential_eq_sum D p (total D p g) x.1.state
    ⟨x.1.label, x.2⟩).trans ?_
  change _ = (∑ I, ReducedCube.edgeMap (ZMod 2) D p I x.1.state (g I)) ⟨x.1.label, x.2⟩
  exact (Finset.sum_apply _ _ _).symm

/-- The reduced Khovanov modules of the vertices, with the edge maps, are a cube complex. -/
def khovanov : CubeComplex (ZMod 2) D.numCrossings where
  X I := VertexModule (ZMod 2) D p I
  d I J := ReducedCube.edgeMap (ZMod 2) D p I J
  d_eq_zero I J h := edgeMap_eq_zero D p fun h' => h h'.le
  sum_d_comp_d I K := by
    refine LinearMap.ext fun f => ?_
    have h := LinearMap.congr_fun
      (ReducedSanity.reducedDifferential_comp_self (ZMod 2) D.isPlanar p)
      (total D p (Pi.single I f))
    rw [LinearMap.comp_apply, reducedDifferential_total, reducedDifferential_total,
      LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff] at h
    have hK := congrFun h K
    have hI : ∀ J, ∑ I', ReducedCube.edgeMap (ZMod 2) D p I' J (Pi.single I f I') =
        ReducedCube.edgeMap (ZMod 2) D p I J f := fun J => by
      rw [Finset.sum_eq_single I, Pi.single_eq_same]
      · intro I' _ hI'
        rw [Pi.single_eq_of_ne hI', map_zero]
      · exact fun h => absurd (Finset.mem_univ I) h
    simp only [hI] at hK
    simpa using hK

/-- The homology of the cube complex of the reduced Khovanov modules is the reduced Khovanov
homology: the sum of its groups over all bidegrees. -/
theorem homology_khovanov (o : D.Orientation) : Nonempty ((khovanov D p).Homology ≃ₗ[ZMod 2]
    DirectSum (ℤ × ℤ) fun q => reducedHomology (ZMod 2) D o p q.1 q.2) := by
  obtain ⟨e⟩ := ReducedSanity.directSum_reducedHomology_linearEquiv (ZMod 2) D.isPlanar o p
  let t : (∀ I, (khovanov D p).X I) ≃ₗ[ZMod 2] (ReducedState D p → ZMod 2) := total D p
  refine ⟨(DifferentialModule.homologyCongr t (khovanov D p).differential
    (reducedDifferential (ZMod 2) D p) fun g => ?_).trans e.symm⟩
  refine Eq.trans (congrArg t (funext fun J => ?_)) (reducedDifferential_total D p g).symm
  exact LinearMap.sum_apply _ _ _

/-- The homology of a vertex of this complex is its reduced module, as the differential of a vertex
is zero. -/
def vertexEquiv (I : Fin D.numCrossings → Bool) :
    (khovanov D p).VertexHomology I ≃ₗ[ZMod 2] VertexModule (ZMod 2) D p I :=
  have h : (khovanov D p).d I I = 0 := edgeMap_eq_zero D p (lt_irrefl I)
  (Submodule.quotEquivOfEqBot _ (by
    rw [h, LinearMap.range_zero]
    exact Submodule.ker_subtype _)).trans
      (LinearEquiv.ofTop _ (by rw [h, LinearMap.ker_zero]))

/-- The first page of this complex is the reduced Khovanov complex. -/
theorem hasKhovanovPage_khovanov : HasKhovanovPage D p (khovanov D p) := by
  refine ⟨vertexEquiv D p, fun I J h z => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  rfl

/-- A diagram has a Khovanov cube for every space whose hat Heegaard Floer homology is the reduced
Khovanov homology of the diagram. -/
theorem hasKhovanovCube_of_isHatHomology {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (o : D.Orientation) (h : IsHatHomology Y
      (DirectSum (ℤ × ℤ) fun q => reducedHomology (ZMod 2) D o p q.1 q.2)) :
    HasKhovanovCube D p Y := by
  refine ⟨khovanov D p, hasKhovanovPage_khovanov D p, ?_⟩
  obtain ⟨e⟩ := homology_khovanov D p o
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h₁, h₂, h₃, h₄, ⟨f⟩⟩ := h
  exact ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h₁, h₂, h₃, h₄, ⟨e.trans f⟩⟩

end Khovanov

/-- The diagram of the unknot with one crossing has a Khovanov cube for the three-sphere. -/
theorem hasKhovanovCube_kink : HasKhovanovCube Example.kink ReducedSanity.kinkArc
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine hasKhovanovCube_of_isHatHomology _ _ Example.kinkOrientation ?_
  obtain ⟨e⟩ := ReducedSanity.directSum_reducedHomology_kink (ZMod 2)
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h₁, h₂, h₃, h₄, ⟨f⟩⟩ := isHatHomology_sphere
  exact ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h₁, h₂, h₃, h₄,
    ⟨e.trans ((LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)).trans f)⟩⟩

/-- Only compact spaces have a Khovanov cube. -/
theorem compactSpace_of_hasKhovanovCube {D : PD} {p : D.Edge} {Y : Type} [TopologicalSpace Y]
    [T2Space Y] (h : HasKhovanovCube D p Y) : CompactSpace Y :=
  h.elim fun _ h => h.2.compactSpace

/-- A square of the cube has no vertices but its four corners. -/
theorem eq_of_mem_square {n : ℕ} {I J J' K M : Fin n → Bool} (hJ : I ⋖ J) (hJ' : I ⋖ J')
    (hK : J ⋖ K) (hK' : J' ⋖ K) (h : J ≠ J') (h₁ : I ≤ M) (h₂ : M ≤ K) :
    M = I ∨ M = J ∨ M = J' ∨ M = K := by
  have hs : J ⊔ J' = K := (hK.eq_or_eq le_sup_left (sup_le hK.le hK'.le)).resolve_left fun h' =>
    h ((hJ.eq_or_eq hJ'.le (sup_eq_left.1 h')).resolve_left hJ'.lt.ne').symm
  have hM : M = M ⊓ J ⊔ M ⊓ J' := by rw [← inf_sup_left, hs, inf_eq_left.2 h₂]
  rcases hJ.eq_or_eq (le_inf h₁ hJ.le) inf_le_right with h3 | h3 <;>
    rcases hJ'.eq_or_eq (le_inf h₁ hJ'.le) inf_le_right with h4 | h4 <;> rw [h3, h4] at hM
  · exact .inl (hM.trans (sup_idem I))
  · exact .inr (.inr (.inl (hM.trans (sup_eq_right.2 hJ'.le))))
  · exact .inr (.inl (hM.trans (sup_eq_left.2 hJ.le)))
  · exact .inr (.inr (.inr (hM.trans hs)))

/-- In a cube complex the maps along the four edges of a square anticommute on homology. -/
theorem edgeMap_edgeMap {R : Type*} [CommRing R] {n : ℕ} (C : CubeComplex R n)
    {I J J' K : Fin n → Bool} (hJ : I ⋖ J) (hJ' : I ⋖ J') (hK : J ⋖ K) (hK' : J' ⋖ K) (h : J ≠ J')
    (z : C.VertexHomology I) :
    C.edgeMap hK (C.edgeMap hJ z) = -C.edgeMap hK' (C.edgeMap hJ' z) := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  have hs : C.d J K (C.d I J x) + C.d J' K (C.d I J' x) = -C.d K K (C.d I K x) := by
    have h0 := LinearMap.congr_fun (C.sum_d_comp_d I K) x
    rw [LinearMap.sum_apply, ← Finset.sum_subset (Finset.subset_univ {I, J, J', K})] at h0
    · rw [Finset.sum_insert (by simp [hJ.ne, hJ'.ne, (hJ.lt.trans hK.lt).ne]),
        Finset.sum_insert (by simp [h, hK.ne]), Finset.sum_pair hK'.ne] at h0
      simp only [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero, zero_add,
        LinearMap.zero_apply] at h0
      rw [eq_neg_iff_add_eq_zero, add_assoc, h0]
    · intro M _ hM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      by_cases h₁ : I ≤ M
      · by_cases h₂ : M ≤ K
        · exact absurd (eq_of_mem_square hJ hJ' hK hK' h h₁ h₂) hM
        · rw [C.d_eq_zero M K h₂, LinearMap.zero_comp, LinearMap.zero_apply]
      · rw [C.d_eq_zero I M h₁, LinearMap.comp_zero, LinearMap.zero_apply]
  refine (eq_neg_iff_add_eq_zero.2 ?_)
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨-C.d I K x, by simpa using hs.symm⟩

/-- The components of the differential of a cube complex. -/
theorem differential_apply {R : Type*} [CommRing R] {n : ℕ} (C : CubeComplex R n) (g : ∀ I, C.X I)
    (J : Fin n → Bool) : C.differential g J = ∑ I, C.d I J (g I) := by
  change (∑ I, C.d I J ∘ₗ LinearMap.proj I) g = _
  rw [LinearMap.sum_apply]
  rfl

/-- Every vertex of a cube complex is a complex. -/
theorem d_comp_d_self {R : Type*} [CommRing R] {n : ℕ} (C : CubeComplex R n) (I : Fin n → Bool) :
    C.d I I ∘ₗ C.d I I = 0 := by
  rw [← C.sum_d_comp_d I I, Fintype.sum_eq_single I]
  intro J hJ
  by_cases h : I ≤ J
  · rw [C.d_eq_zero J I fun h' => hJ (le_antisymm h' h), LinearMap.zero_comp]
  · rw [C.d_eq_zero I J h, LinearMap.comp_zero]

/-- The differential of the whole complex squares to zero. -/
theorem differential_comp_self {R : Type*} [CommRing R] {n : ℕ} (C : CubeComplex R n) :
    C.differential ∘ₗ C.differential = 0 := by
  refine LinearMap.ext fun g => funext fun K => ?_
  have h (I : Fin n → Bool) := LinearMap.congr_fun (C.sum_d_comp_d I K) (g I)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  simp only [LinearMap.comp_apply, differential_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun I _ => h I

section OneEdge

variable {R : Type*} [CommRing R] (C : CubeComplex R 1)

/-- The edge of the cube of dimension one. -/
theorem covBy : (fun _ => false : Fin 1 → Bool) ⋖ fun _ => true :=
  Pi.covBy_iff.2 ⟨0, by decide, fun j hj => absurd (Subsingleton.elim j 0) hj⟩

/-- The differential of a complex over the cube with one edge, at the lower vertex. -/
theorem differential_lower (g : ∀ I, C.X I) :
    C.differential g (fun _ => false) = C.d _ _ (g fun _ => false) := by
  rw [differential_apply, Fintype.sum_eq_single fun _ => false]
  intro I hI
  obtain rfl : I = fun _ => true := by revert I; decide
  rw [C.d_eq_zero _ _ covBy.lt.not_ge, LinearMap.zero_apply]

/-- The differential of a complex over the cube with one edge, at the upper vertex. -/
theorem differential_upper (g : ∀ I, C.X I) : C.differential g (fun _ => true) =
    C.d _ _ (g fun _ => false) + C.d _ _ (g fun _ => true) := by
  rw [differential_apply, Fintype.sum_eq_add (fun _ => false) (fun _ => true) covBy.ne]
  intro I hI
  exact absurd hI (by revert I; decide)

/-- Chains of a complex over the cube with one edge are given by their two parts. -/
theorem exists_chain (x : C.X fun _ => false) (y : C.X fun _ => true) :
    ∃ g : ∀ I, C.X I, g (fun _ => false) = x ∧ g (fun _ => true) = y :=
  ⟨Function.update (Function.update 0 _ x) _ y, by
    rw [Function.update_of_ne covBy.ne, Function.update_self], Function.update_self _ _ _⟩

/-- Chains of a complex over the cube with one edge are equal when their two parts are. -/
theorem chain_ext {g g' : ∀ I, C.X I} (h₀ : g (fun _ => false) = g' fun _ => false)
    (h₁ : g (fun _ => true) = g' fun _ => true) : g = g' := by
  funext I
  have hI : I = (fun _ => false) ∨ I = fun _ => true := by revert I; decide
  rcases hI with rfl | rfl
  · exact h₀
  · exact h₁

/-- When the map of the only edge is surjective on homology, the homology of the whole complex is
the kernel of this map. -/
theorem nonempty_homology_equiv_ker (hs : Function.Surjective (C.edgeMap covBy)) :
    Nonempty (C.Homology ≃ₗ[R] LinearMap.ker (C.edgeMap covBy)) := by
  have mem : ∀ g : ∀ I, C.X I, g ∈ LinearMap.ker C.differential ↔
      C.d _ _ (g fun _ => false) = (0 : C.X fun _ => false) ∧
        C.d _ _ (g fun _ => false) + C.d _ _ (g fun _ => true) = (0 : C.X fun _ => true) := by
    intro g
    rw [LinearMap.mem_ker, ← differential_lower, ← differential_upper]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => chain_ext C h.1 h.2⟩
  let φ : LinearMap.ker C.differential →ₗ[R] C.VertexHomology fun _ => false :=
    Submodule.mkQ _ ∘ₗ ((LinearMap.proj (φ := C.X) fun _ => false).restrict
      (p := LinearMap.ker C.differential) fun g hg => ((mem g).1 hg).1)
  have hr : LinearMap.range φ = LinearMap.ker (C.edgeMap covBy) := by
    ext z
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2
        ⟨-g fun _ => true, (map_neg _ _).trans (eq_neg_of_add_eq_zero_left ((mem g).1 hg).2).symm⟩
    · intro hz
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hz)
      obtain ⟨g, rfl, hg⟩ := exists_chain C x (-w)
      refine ⟨⟨g, (mem g).2 ⟨hx, ?_⟩⟩, rfl⟩
      rw [hg, map_neg, hw]
      exact add_neg_cancel _
  have hk : LinearMap.ker φ = (LinearMap.range C.differential).submoduleOf _ := by
    ext ⟨g, hg⟩
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 h)
      have hy : C.d _ _ y = g fun _ => false := hy
      have hd := LinearMap.congr_fun (C.d_comp_d_of_covBy covBy) y
      rw [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply, hy] at hd
      have hx : (g fun _ => true) - C.d _ _ y ∈
          LinearMap.ker (C.d (fun _ => true) fun _ => true) := by
        rw [LinearMap.mem_ker, map_sub, hd, sub_neg_eq_add, add_comm]
        exact ((mem g).1 hg).2
      obtain ⟨z, hz⟩ := hs (Submodule.Quotient.mk ⟨_, hx⟩)
      obtain ⟨⟨z, hz'⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 hz
      have hw : C.d _ _ w = C.d _ _ z - ((g fun _ => true) - C.d _ _ y) := hw
      obtain ⟨f, hf₀, hf₁⟩ := exists_chain C (y + z) (-w)
      refine ⟨f, chain_ext C ?_ ?_⟩
      · rw [differential_lower, hf₀, map_add, hy, LinearMap.mem_ker.1 hz', add_zero]
        rfl
      · rw [differential_upper, hf₀, hf₁, map_add, map_neg, hw]
        change _ = g fun _ => true
        abel
    · rintro ⟨f, hf⟩
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨f fun _ => false, ?_⟩
      exact (differential_lower C f).symm.trans (congrFun hf _)
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))⟩

end OneEdge

/-- The map of the only edge of the cube of the unknot diagram with one crossing is surjective: it
merges two circles. -/
theorem surjective_edgeMap_kink (p : kinkPos.Edge) : Function.Surjective
    (ReducedCube.edgeMap (ZMod 2) kinkPos p (fun _ => false) fun _ => true) := by
  intro (f' : {ℓ : kinkPos.Circle (fun _ => true) → Bool //
    ℓ (kinkPos.circleOf _ p) = false} → ZMod 2)
  let ℓ₀ : {ℓ : kinkPos.Circle (fun _ => false) → Bool //
    ℓ (kinkPos.circleOf _ p) = false} := ⟨fun _ => false, rfl⟩
  refine ⟨fun ℓ => if ℓ = ℓ₀ then f' ⟨fun _ => false, rfl⟩ else 0, funext fun ℓ' => ?_⟩
  refine (ReducedCubeTest.edgeMap_apply _ _ _ _ _ _ ℓ').trans ?_
  rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ h => by rw [if_neg h, zero_mul])
    fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
  have h₁ : ∀ (p : kinkPos.Edge) (ℓ' : {ℓ : kinkPos.Circle (fun _ => true) → Bool //
      ℓ (kinkPos.circleOf _ p) = false}), ℓ' = ⟨fun _ => false, rfl⟩ := by
    decide +kernel
  have h₂ : ∑ c, edgeIncidence mulCoeff comulCoeff kinkPos c ⟨fun _ => false, fun _ => false⟩
      ⟨fun _ => true, fun _ => false⟩ = 1 := by
    decide +kernel
  rw [h₁ p ℓ']
  refine (congrArg (f' ⟨fun _ => false, rfl⟩ * ·) (congrArg Int.cast h₂)).trans ?_
  rw [Int.cast_one, mul_one]

/-- A cube complex whose first page is the reduced Khovanov complex of the unknot diagram with one
crossing has homology of dimension one. -/
theorem finrank_homology_of_hasKhovanovPage_kink (p : kinkPos.Edge)
    (C : CubeComplex.{0, 0} (ZMod 2) kinkPos.numCrossings) (h : HasKhovanovPage kinkPos p C) :
    Module.finrank (ZMod 2) C.Homology = 1 := by
  obtain ⟨ψ, hψ⟩ := h
  let C' : CubeComplex (ZMod 2) 1 := C
  have hs : Function.Surjective (C'.edgeMap covBy) := fun z => by
    obtain ⟨x, hx⟩ := surjective_edgeMap_kink p (ψ (fun _ => true) z)
    refine ⟨(ψ fun _ => false).symm x, (ψ fun _ => true).injective ?_⟩
    exact (hψ _ _ covBy _).trans ((congrArg (ReducedCube.edgeMap (ZMod 2) kinkPos _ _ _)
      ((ψ fun _ => false).apply_symm_apply x)).trans hx)
  have h₀ : Module.finrank (ZMod 2) (C'.VertexHomology fun _ => false) = 2 :=
    (ψ fun _ => false).finrank_eq.trans
      ((ReducedCubeTest.finrank_vertexModule _ p _).trans (by decide +kernel))
  have h₁ : Module.finrank (ZMod 2) (C'.VertexHomology fun _ => true) = 1 :=
    (ψ fun _ => true).finrank_eq.trans
      ((ReducedCubeTest.finrank_vertexModule _ p _).trans (by decide +kernel))
  have : FiniteDimensional (ZMod 2) (C'.VertexHomology fun _ => false) :=
    FiniteDimensional.of_finrank_pos (by rw [h₀]; exact two_pos)
  have hk := (C'.edgeMap covBy).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hs, finrank_top, h₀, h₁] at hk
  obtain ⟨e⟩ := nonempty_homology_equiv_ker C' hs
  exact e.finrank_eq.trans (by omega)

end Published2.KhovanovCubeTest
