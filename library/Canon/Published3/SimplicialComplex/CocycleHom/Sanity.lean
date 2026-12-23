/-
Tests for the homomorphism of the fundamental group of a simplicial 1-cocycle.
-/
import Canon.Lemmas.Covering.SimplicialUniqueness
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.Links3.SimplicialComplex.CocycleTransport
import Canon.Published3.SimplicialComplex.CocycleHom

/-!
# Tests for `Published3.IsCocycleHom`

* Every cocycle of a finite complex has exactly one homomorphism.
* Its value on a loop of three edges is the product of the values of the cocycle; on the hollow
  triangle it need not be trivial.
* For a connected complex it is trivial if and only if the cocycle is a coboundary.
-/

namespace Published3.CocycleHomSanity

open AbstractSimplicialComplex Published2 Published3.SimplicialComplex Set SpineModels unitInterval

section General

variable {E G : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [DecidableEq E]
  [CommGroup G] {K : Geometry.SimplicialComplex ℝ E}
  (c : SimplicialCocycle K.toPreAbstractSimplicialComplex.addSingletons G)

/-- The value on a loop of three edges is the product of the values of the cocycle. -/
theorem value_triangle {u v w : E}
    (huv : {u, v} ∈ K.faces) (hvw : {v, w} ∈ K.faces) (hwu : {w, u} ∈ K.faces) {x y z : K.space}
    (p : Path x y) (q : Path y z) (r : Path z x) (hp : IsStraight u v p) (hq : IsStraight v w q)
    (hr : IsStraight w u r) (φ : FundamentalGroup K.space x →* G) (hφ : IsCocycleHom c φ) :
    φ (.fromPath (.mk ((p.trans q).trans r))) = c u v * c v w * c w u := by
  obtain ⟨F, hF, hφ⟩ := hφ
  rw [hφ, F.map_trans, F.map_trans, hF _ _ huv _ _ _ hp, hF _ _ hvw _ _ _ hq, hF _ _ hwu _ _ _ hr]

/-- For a connected complex the homomorphism is trivial if and only if the cocycle is a
coboundary. -/
theorem isCocycleHom_one_iff [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [PathConnectedSpace K.space] {x : K.space} :
    IsCocycleHom c (1 : FundamentalGroup K.space x →* G) ↔ c.IsCoboundary := by
  constructor
  · rintro ⟨F, hF, h1⟩
    classical
    let p (a : K.space) : Path x a := (PathConnectedSpace.joined x a).somePath
    refine ⟨fun a => if h : a ∈ K.space then F.toFun (p ⟨a, h⟩) else 1, fun a b hab => ?_⟩
    rcases hab with hab | ⟨v, hv⟩
    · have hline (t : I) : AffineMap.lineMap a b (t : ℝ) ∈ K.space :=
        K.convexHull_subset_space hab ((convex_convexHull ℝ _).lineMap_mem
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) t.2)
      have ha : a ∈ K.space := by simpa using hline 0
      have hb : b ∈ K.space := by simpa using hline 1
      let γ : Path (⟨a, ha⟩ : K.space) ⟨b, hb⟩ :=
        { toFun := fun t => ⟨_, hline t⟩
          continuous_toFun :=
            (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      have h := h1 (((p _).trans γ).trans (p _).symm)
      rw [F.map_trans, F.map_trans, F.toFun_symm, hF a b hab _ _ γ fun _ => rfl,
        MonoidHom.one_apply] at h
      simp only [ha, hb, dite_true]
      exact eq_inv_mul_of_mul_eq (mul_inv_eq_one.1 h.symm)
    · obtain rfl : a = b := (Finset.mem_singleton.1 (hv ▸ Finset.mem_insert_self a {b})).trans
        (Finset.mem_singleton.1 (hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm
      rw [inv_mul_cancel]
      exact c.map_self a
  · rintro ⟨k, hk⟩
    refine ⟨{ toFun := fun {y z} _ => (k y)⁻¹ * k z
              map_trans := fun _ _ => by group
              map_homotopic := fun _ => rfl }, fun a b hab y z γ hγ => ?_, fun γ => ?_⟩
    · have hy : y.1 = a := by simpa using hγ 0
      have hz : z.1 = b := by simpa using hγ 1
      change (k y)⁻¹ * k z = c a b
      rw [hy, hz, hk a b (Or.inl hab)]
    · exact (inv_mul_cancel _).symm

end General

variable {V : Type} [Fintype V] [DecidableEq V] {G : Type} [CommGroup G]
  {K : AbstractSimplicialComplex V}
  (c : SimplicialCocycle
    (realise K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex.addSingletons G)

/-- Every cocycle has a homomorphism. -/
theorem exists_isCocycleHom (x : (realise K.toPreAbstractSimplicialComplex).space) :
    ∃ φ : FundamentalGroup (realise K.toPreAbstractSimplicialComplex).space x →* G,
      IsCocycleHom c φ :=
  let ⟨F, hF⟩ := exists_pathTransport c
  let ⟨φ, hφ⟩ := exists_hom F x
  ⟨φ, F, hF, hφ⟩

variable {c}

/-- A cocycle has at most one homomorphism. -/
theorem isCocycleHom_unique {x : (realise K.toPreAbstractSimplicialComplex).space}
    {φ ψ : FundamentalGroup (realise K.toPreAbstractSimplicialComplex).space x →* G}
    (hφ : IsCocycleHom c φ) (hψ : IsCocycleHom c ψ) : φ = ψ := by
  unfold IsCocycleHom at hφ hψ
  revert x φ ψ
  rw [space_realise K]
  rintro x φ ψ ⟨F, hF, hφ⟩ ⟨F', hF', hψ⟩
  let D : PathTransport K.stdRealization G :=
    { toFun := fun γ => F.toFun γ / F'.toFun γ
      map_trans := fun γ γ' => by rw [F.map_trans, F'.map_trans, mul_div_mul_comm]
      map_homotopic := fun h => by rw [F.map_homotopic h, F'.map_homotopic h] }
  choose v hv using K.exists_mem_openStar
  let u (y : K.stdRealization) : G :=
    (D.toFun (K.linePath y (K.vertex (v y)) (K.lineMap_vertex_mem_realization (hv y))))⁻¹
  have hu : D.IsPotentialOn univ u := by
    have hcov : (⋃ i, K.openStarB i) = univ := iUnion_eq_univ_iff.2 K.exists_mem_openStar
    rw [← hcov]
    refine PathTransport.IsPotentialOn.iUnion K.isOpen_openStar fun i y z γ hγ => ?_
    have key {w : K.stdRealization} (hw : w ∈ K.openStarB i) :
        D.toFun (K.linePath w (K.vertex i) (K.lineMap_vertex_mem_realization hw)) = (u w)⁻¹ := by
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 w.2
      have hmem {j : V} (hj : w ∈ K.openStarB j) : j ∈ s :=
        mem_of_mem_closedFace_of_ne_zero hws hj.ne'
      have hmem' {j : V} (hj : w ∈ K.openStarB j) : (K.vertex j).1 ∈ closedFace s := by
        rw [coe_vertex]
        exact single_mem_closedFace (hmem hj)
      have hline (t : I) : (1 - (t : ℝ)) • (K.vertex (v w)).1 + (t : ℝ) • (K.vertex i).1 ∈
          K.stdRealization := closedFace_subset_realization K hs
        (convex_closedFace s (hmem' (hv w)) (hmem' hw) (sub_nonneg.2 t.2.2) t.2.1 (by ring))
      have h1 : D.toFun (K.linePath _ _ hline) = 1 := by
        have hst : IsStraight (corner (v w)) (corner i) (K.linePath _ _ hline) := fun t => by
          rw [linePath_apply, coe_vertex, coe_vertex]
          exact (AffineMap.lineMap_apply_module _ _ _).symm
        have hf : {corner (v w), corner i} ∈
            (realise K.toPreAbstractSimplicialComplex).faces :=
          mem_faces_realise_iff.2 ⟨{v w, i}, (K.isRelLowerSet_faces hs).2
            (by simp [Finset.insert_subset_iff, hmem (hv w), hmem hw]) (by simp),
            by simp [Finset.image_insert]⟩
        exact (congrArg₂ (· / ·) (hF _ _ hf _ _ _ hst) (hF' _ _ hf _ _ _ hst)).trans (div_self' _)
      rw [← K.map_linePath_mul D hs hws (hmem' (hv w)) (hmem' hw)
        (K.lineMap_vertex_mem_realization (hv w)) hline, h1, mul_one]
      exact (inv_inv _).symm
    have hy : y ∈ K.openStarB i := by simpa using hγ 0
    have hz : z ∈ K.openStarB i := by simpa using hγ 1
    have h := K.map_mul_linePath_vertex D γ hγ (K.lineMap_vertex_mem_realization hy)
      (K.lineMap_vertex_mem_realization hz)
    rw [key hy, key hz] at h
    exact mul_inv_eq_iff_eq_mul.1 h
  refine MonoidHom.ext fun g => ?_
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have h := hu γ fun _ => mem_univ _
  rw [inv_mul_cancel] at h
  exact (hφ γ).trans ((div_eq_one.1 h).trans (hψ γ).symm)

/-- On the hollow triangle a cocycle has a homomorphism that is not trivial. -/
theorem exists_isCocycleHom_ne_one :
    ∃ (c : SimplicialCocycle hollowTriangle.toPreAbstractSimplicialComplex.addSingletons
      (Multiplicative ℤ)) (x : hollowTriangle.space)
      (φ : FundamentalGroup hollowTriangle.space x →* Multiplicative ℤ),
      IsCocycleHom c φ ∧ φ ≠ 1 := by
  obtain ⟨c, hc⟩ := exists_triangle_cocycle (n := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]])
    (by decide)
  obtain ⟨x, y, z, p, q, r, hp, hq, hr⟩ := exists_triangle_paths
  obtain ⟨φ, hφ⟩ := exists_isCocycleHom c x
  refine ⟨c, x, φ, hφ, fun h1 => ?_⟩
  have h := value_triangle c (pair_mem_hollowTriangle _ _) (pair_mem_hollowTriangle _ _)
    (pair_mem_hollowTriangle _ _) p q r hp hq hr φ hφ
  rw [h1, hc, hc, hc] at h
  exact absurd (Multiplicative.ofAdd.injective h) (by decide)

end Published3.CocycleHomSanity
