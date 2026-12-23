import Canon.Lemmas.AlgebraicTopology.KanRealization.PointedMaps
import Canon.Lemmas.Links3.SimplicialSet.NerveEdge
import Canon.Published3.SimplicialSet.HomotopyComparison

/-!
# Tests for the map from simplicial to topological homotopy classes

* For a Kan complex the map is a bijection.
* It is natural, sends the constant simplex to the constant loop, and in dimension zero sends a
  vertex to its path component.
* It carries the product of simplicial homotopy classes, given by the faces of a simplex of the next
  dimension, to the product of the homotopy group.
* The loop of a simplex in coordinates.
* In the nerve of a group the edges of the elements represent the elements of the fundamental group,
  and products go to products.
-/

namespace Published3

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet SimplexCube
open CobordismProgram.Realization (mem_range_toTop_boundary)
open scoped unitInterval Topology

variable {X Y : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

section Kan

/-- The map of the cube onto the realized standard simplex. -/
private noncomputable def cubeToTop (n : ℕ) : C(I^(Fin n), |(Δ[n] : SSet.{u})|) :=
  ⟨fun t => (⦋n⦌ : SimplexCategory).toTopHomeo.symm (cubeSimplex n t),
    (⦋n⦌ : SimplexCategory).toTopHomeo.symm.continuous.comp (cubeSimplex n).continuous⟩

private theorem cubeToTop_surjective : Function.Surjective (cubeToTop.{u} n) :=
  (⦋n⦌ : SimplexCategory).toTopHomeo.symm.surjective.comp (cubeSimplex_surjective n)

private theorem cubeToTop_mem_iff {t : I^(Fin n)} :
    cubeToTop.{u} n t ∈ Set.range (SSet.toTop.map (boundary n : (Δ[n] : SSet.{u}).Subcomplex).ι) ↔
      t ∈ Cube.boundary (Fin n) := by
  refine ⟨fun h => ?_, toTopHomeo_symm_cubeSimplex_mem⟩
  obtain ⟨i, hi⟩ := (mem_range_toTop_boundary _).1 h
  exact mem_boundary_of_cubeSimplex_eq_zero (i := i)
    (by rwa [cubeToTop, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at hi)

private theorem cubeToTop_eq {t t' : I^(Fin n)} (h : cubeToTop.{u} n t = cubeToTop n t') :
    t = t' ∨ t ∈ Cube.boundary (Fin n) ∧ t' ∈ Cube.boundary (Fin n) :=
  eq_or_mem_boundary_of_cubeSimplex_eq ((⦋n⦌ : SimplexCategory).toTopHomeo.symm.injective h)

/-- Maps of the realized simplex are homotopic relative to the boundary exactly when they are so on
the cube. -/
private theorem homotopicRel_comp_cubeToTop_iff {Z : Type*} [TopologicalSpace Z]
    {φ ψ : C(|(Δ[n] : SSet.{u})|, Z)} :
    (φ.comp (cubeToTop n)).HomotopicRel (ψ.comp (cubeToTop n)) (Cube.boundary (Fin n)) ↔
      φ.HomotopicRel ψ
        (Set.range (SSet.toTop.map (boundary n : (Δ[n] : SSet.{u}).Subcomplex).ι)) := by
  have : T2Space |(Δ[n] : SSet.{u})| := t2Space_toTop
  constructor
  · rintro ⟨H⟩
    obtain ⟨K, hK⟩ := exists_factor ((ContinuousMap.id I).prodMap (cubeToTop.{u} n))
      (Function.surjective_id.prodMap cubeToTop_surjective) H.toContinuousMap
      fun ⟨τ, a⟩ ⟨τ', a'⟩ h => by
        obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
        rcases cubeToTop_eq h' with rfl | ⟨ha, ha'⟩
        · rfl
        · exact (H.eq_fst τ ha).trans ((congrArg φ h').trans (H.eq_fst τ ha').symm)
    refine ⟨{ toFun := K
              continuous_toFun := K.continuous
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_
              prop' := fun τ p hp => ?_ }⟩ <;>
      obtain ⟨t, rfl⟩ := cubeToTop_surjective p
    · exact (hK (0, t)).trans (H.apply_zero t)
    · exact (hK (1, t)).trans (H.apply_one t)
    · exact (hK (τ, t)).trans (H.eq_fst τ (cubeToTop_mem_iff.1 hp))
  · rintro ⟨F⟩
    exact ⟨{ toFun := fun q => F (q.1, cubeToTop n q.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun t => F.map_zero_left (cubeToTop n t)
             map_one_left := fun t => F.map_one_left (cubeToTop n t)
             prop' := fun r t ht => F.prop' r (cubeToTop n t) (cubeToTop_mem_iff.2 ht) }⟩

/-- The generalized loop of a pointed simplex as a map of the realized standard simplex. -/
private theorem simplexMap_comp_cubeSimplex (f : Δ[n] ⟶ X) :
    (simplexMap (yonedaEquiv f)).comp (cubeSimplex n) =
      (SSet.toTop.map f).hom.comp (cubeToTop n) :=
  ContinuousMap.ext fun _ => simplexMap_yonedaEquiv _ _

/-- For a Kan complex the simplicial homotopy classes correspond to the elements of the homotopy
group of the realization. -/
theorem bijective_simplicialHomotopyToTop [KanComplex X] :
    Function.Bijective (simplicialHomotopyToTop X n x) := by
  constructor
  · intro c d h
    obtain ⟨f, rfl⟩ := c.eq_homotopyClass
    obtain ⟨g, rfl⟩ := d.eq_homotopyClass
    have h1 : ((simplexMap (yonedaEquiv f.map)).comp (cubeSimplex n)).HomotopicRel
        ((simplexMap (yonedaEquiv g.map)).comp (cubeSimplex n)) (Cube.boundary (Fin n)) :=
      Quotient.exact h
    rw [simplexMap_comp_cubeSimplex, simplexMap_comp_cubeSimplex, homotopicRel_comp_cubeToTop_iff,
      homotopicRel_toTop_map_iff] at h1
    obtain ⟨K, h₀, h₁, hK⟩ := h1
    exact RelativeMorphism.Homotopy.eq ⟨K, h₀, h₁, hK.trans (congrArg _ f.comm)⟩
  · intro z
    induction z using Quotient.inductionOn with | h γ => ?_
    have : T2Space |(Δ[n] : SSet.{u})| := t2Space_toTop
    obtain ⟨F, hF⟩ := exists_factor (cubeToTop.{u} n) cubeToTop_surjective γ.1
      fun a a' h => (cubeToTop_eq h).elim (congrArg _)
        fun h' => (GenLoop.boundary γ a h'.1).trans (GenLoop.boundary γ a' h'.2).symm
    obtain ⟨f, hf, hFf⟩ := exists_hom_homotopicRel (boundary n) (SSet.const x) F fun a => by
      obtain ⟨t, ht⟩ := cubeToTop_surjective.{u} (SSet.toTop.map (boundary n).ι a)
      rw [Published3.toTop_map_const, ← ht, hF]
      exact GenLoop.boundary γ t (cubeToTop_mem_iff.1 ⟨a, ht.symm⟩)
    refine ⟨(⟨f, hf⟩ : X.PtSimplex n x).homotopyClass, Quotient.sound ?_⟩
    change ((simplexMap (yonedaEquiv f)).comp (cubeSimplex n)).HomotopicRel γ.1 _
    rw [simplexMap_comp_cubeSimplex, ← show F.comp (cubeToTop n) = γ.1 from ContinuousMap.ext hF]
    exact (homotopicRel_comp_cubeToTop_iff.2 hFf).symm

end Kan

section Properties

/-- The class of the constant simplex is the class of the constant generalized loop. -/
theorem simplicialHomotopyToTop_const :
    simplicialHomotopyToTop X n x (RelativeMorphism.const : X.PtSimplex n x).homotopyClass =
      Quotient.mk _ GenLoop.const :=
  congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ =>
    (simplexMap_yonedaEquiv _ _).trans (Published3.toTop_map_const x _))

/-- Naturality: if `γ` represents the image of the class of a simplex, then `|g| ∘ γ` represents the
image of the class of its image under the simplicial map `g`. -/
theorem simplicialHomotopyToTop_postcomp (g : X ⟶ Y) (f : X.PtSimplex n x)
    {γ : GenLoop (Fin n) |X| (realizationPoint x)}
    {γ' : GenLoop (Fin n) |Y| (realizationPoint (g.app _ x))}
    (hγ : ∀ t, γ' t = SSet.toTop.map g (γ t))
    (h : simplicialHomotopyToTop X n x f.homotopyClass = Quotient.mk _ γ) :
    simplicialHomotopyToTop Y n (g.app _ x)
      (f.homotopyClass.postcomp (RelativeMorphism.ofSimplex₀ g x _ rfl) rfl) = Quotient.mk _ γ' := by
  obtain ⟨H⟩ := Quotient.exact h
  refine Quotient.sound ⟨(H.compContinuousMap (SSet.toTop.map g).hom).cast
    (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => (hγ t).symm)⟩
  exact (toTop_map_simplexMap g _ _).trans
    (congrArg (fun s => simplexMap s _) (yonedaEquiv_comp _ _).symm)

/-- In dimension zero the class of a vertex goes to the path component of its point. -/
theorem simplicialHomotopyToTop_zero (f : X.PtSimplex 0 x) :
    HomotopyGroup.pi0EquivZerothHomotopy (simplicialHomotopyToTop X 0 x f.homotopyClass) =
      ZerothHomotopy.mk (realizationPoint (yonedaEquiv f.map)) := by
  refine congrArg ZerothHomotopy.mk (Eq.trans ?_ (realizationPoint_eq_simplexMap _).symm)
  exact congrArg (simplexMap (yonedaEquiv f.map)) (Subsingleton.elim _ _)

private theorem sphereClass_yonedaEquiv (f : X.PtSimplex (n + 1) x) :
    sphereClass ⟨_, isSphere_yonedaEquiv f⟩ =
      simplicialHomotopyToTop X (n + 1) x f.homotopyClass :=
  rfl

/-- Products: if `f`, `fg` and `g` are the last three faces of a simplex whose other faces are
constant, then the class of `fg` is the product of the classes of `g` and `f`. -/
theorem simplicialHomotopyToTop_mul {f g fg : X.PtSimplex (n + 1) x}
    (h : PtSimplex.MulStruct f g fg (Fin.last n)) :
    simplicialHomotopyToTop X (n + 1) x fg.homotopyClass =
      simplicialHomotopyToTop X (n + 1) x g.homotopyClass *
        simplicialHomotopyToTop X (n + 1) x f.homotopyClass := by
  have h0 : X.δ (Fin.natAdd n 0 : Fin (n + 3)) (yonedaEquiv h.map) = yonedaEquiv g.map := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← h.δ_castSucc_castSucc_map]
    rfl
  have h1 : X.δ (Fin.natAdd n 1 : Fin (n + 3)) (yonedaEquiv h.map) = yonedaEquiv fg.map := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← h.δ_succ_castSucc_map]
    rfl
  have h2 : X.δ (Fin.natAdd n 2 : Fin (n + 3)) (yonedaEquiv h.map) = yonedaEquiv f.map := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← h.δ_succ_succ_map]
    rfl
  have key := sphereClass_mul (v := x) (y := yonedaEquiv h.map)
    (fun i hi => by
      rw [← stdSimplex.yonedaEquiv_δ_comp, h.δ_map_of_lt i hi]
      rfl)
    (Fin.forall_fin_succ.2 ⟨h0.symm ▸ isSphere_yonedaEquiv g, Fin.forall_fin_succ.2
      ⟨h1.symm ▸ isSphere_yonedaEquiv fg, Fin.forall_fin_succ.2
        ⟨h2.symm ▸ isSphere_yonedaEquiv f, fun i => i.elim0⟩⟩⟩)
  have hcl (f : X.PtSimplex (n + 1) x) (s : {s : X _⦋n + 1⦌ // IsSphere x s})
      (hs : s.1 = yonedaEquiv f.map) :
      sphereClass s = simplicialHomotopyToTop X (n + 1) x f.homotopyClass :=
    (congrArg sphereClass (Subtype.ext hs)).trans (sphereClass_yonedaEquiv f)
  rwa [hcl g _ h0, hcl f _ h2, hcl fg _ h1, eq_comm] at key

end Properties

section Coordinates

/-- The coordinates of the image of a point of the cube in the simplex. -/
private theorem cubeSimplex_castSucc (t : I^(Fin n)) (i : Fin n) :
    cubeSimplex n t i.castSucc = (∏ j with j < i, (t j : ℝ)) * (1 - t i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simp [cubeSimplex_succ]
    | succ i =>
      rw [cubeSimplex_succ, Fin.castSucc_succ, coneFirst_succ, ih, ← mul_assoc,
        Finset.prod_filter _ fun j => (t j : ℝ), Fin.prod_univ_succ, ← Finset.prod_filter]
      simp [Fin.tail]

/-- The loop of a simplex `f` in coordinates: `t` goes to the point of the realization of `f` with
the barycentric coordinates `1 - t₁, t₁ (1 - t₂), …, t₁ ⋯ tₙ₋₁ (1 - tₙ), t₁ ⋯ tₙ`. -/
theorem simplicialHomotopyToTop_eq_mk (f : X.PtSimplex n x)
    {γ : GenLoop (Fin n) |X| (realizationPoint x)}
    (hγ : ∀ (t : I^(Fin n)) (z : _root_.stdSimplex ℝ (Fin (n + 1))),
      (∀ i : Fin n, z i.castSucc = (∏ j with j < i, (t j : ℝ)) * (1 - t i)) →
        γ t = SSet.toTop.map f.map ((⦋n⦌ : SimplexCategory).toTopHomeo.symm z)) :
    simplicialHomotopyToTop X n x f.homotopyClass = Quotient.mk _ γ :=
  congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t =>
    (simplexMap_yonedaEquiv _ _).trans (hγ t _ (cubeSimplex_castSucc t)).symm)

end Coordinates

section Nerve

open Checks.ClassifyingSpace

variable {G : Type u} [Group G]

/-- In the nerve of a group `G` the edges represent the elements of the fundamental group of the
realization, each of them once: the map is a bijection `G → π₁(|BG|)`. -/
theorem bijective_simplicialHomotopyToTop_nerveEdge :
    Function.Bijective fun g : G =>
      simplicialHomotopyToTop (nerve (SingleObj G)) 1 (vertex G) (nerveEdge g).homotopyClass := by
  have : KanComplex (nerve (SingleObj G)) := HigherCat.kanComplex_nerve_of_groupoid _
  simp only [← sphereClass_yonedaEquiv]
  refine ⟨sphereClass_nerveEdge_injective, fun z => ?_⟩
  obtain ⟨s, rfl⟩ := exists_sphereClass_eq z
  exact ⟨ComposableArrows.map' s.1 0 1,
    congrArg sphereClass (Subtype.ext (nerve_ext (map'_nerveEdge _)))⟩

/-- The edge of a product of elements of a group represents the product of the classes. -/
theorem simplicialHomotopyToTop_nerveEdge_mul (g h : G) :
    simplicialHomotopyToTop (nerve (SingleObj G)) 1 (vertex G) (nerveEdge (g * h)).homotopyClass =
      simplicialHomotopyToTop (nerve (SingleObj G)) 1 (vertex G) (nerveEdge g).homotopyClass *
        simplicialHomotopyToTop (nerve (SingleObj G)) 1 (vertex G) (nerveEdge h).homotopyClass := by
  simp only [← sphereClass_yonedaEquiv, sphereClass_nerveEdge_mul]

end Nerve

end Published3
