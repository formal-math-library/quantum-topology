import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.Character
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.Subfactor.Gap.GradedFields
import Canon.Lemmas.Subfactor.HaagerupLabels
import Canon.Lemmas.Subfactor.LabelHom
import Canon.Lemmas.TensorCat.HomSymm
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeAlternative
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.CyclotomicIndex

/-!
# Index up to `21 / 4`: characters read from a finite principal graph

For a lattice of finite depth of an inclusion of factors the even vertices are the simple objects
of the fusion category of even bimodules, and the right multiplication by the bimodule `M` is
given by the paths of length two in the graph. So eigenvectors of these paths with value `1` at
the base give characters of the fusion rule.

## Main results

* `FarTopology.Subfactor.exists_natCast_mul_sq_eq_of_pathEigen`: natural multiplicities whose
  dimension times the formal codegree of a real character is the global dimension, up to sign.
-/

-- Instances under the binders and subobjects here need the deeper synthesis of pending goals.
set_option maxSynthPendingDepth 3

open CategoryTheory MonoidalCategory TensorCat Subfactor Subfactor.Gap SmallIndexSubfactors

attribute [local instance] Abelian.hasFiniteBiproducts

universe u w

namespace FarTopology.Subfactor

variable {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The paths of length two act on a function on the vertices with eigenvalue `μ` at even
depth. -/
def IsPathEigen (L : LambdaLattice 𝔄) [Fintype L.PrincipalVertex] (μ : ℝ)
    (g : L.PrincipalVertex → ℝ) : Prop :=
  ∀ v, Even v.1 → ∑ u, (L.principalGraph.adj v u : ℝ) *
    ∑ z, (L.principalGraph.adj u z : ℝ) * g z = μ * g v

/-- The kind of the label of a vertex is the parity of its depth. -/
theorem isLeft_eq_decide_even {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {X : L.PrincipalVertex → Label (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)}
    (hX : IsLabelling _ _ L.principalGraph X)
    (hX0 : (X L.principalGraph.base).Iso (Sum.inl (unitSubBimodule _ _ _)))
    (v : L.PrincipalVertex) : (X v).isLeft = decide (Even v.1) := by
  induction' hd : v.1 with d ih generalizing v
  · obtain rfl : v = L.principalGraph.base := by
      have hv' := (L.isMinimalProjection_out v hd).1
      refine L.eq_of_projectionEquiv_out hd rfl ?_
      show LambdaLattice.ProjectionEquiv (L.alg 0 0) v.2.out.1 L.principalGraph.base.2.out.1
      rw [L.eq_one_of_isMinimalProjection_alg_zero_zero hv', L.out_base_eq_one]
      exact LambdaLattice.ProjectionEquiv.refl _ (one_mem _) ⟨IsIdempotentElem.one, star_one 𝔄⟩
    rw [Label.isLeft_of_iso_inl hX0]
    rfl
  · obtain ⟨u, hu, hadj⟩ := L.exists_adj_ne_zero_of_fst_ne_zero v (by omega)
    rw [hX.isLeft_eq_not_of_adj_ne_zero hadj, ih u (by omega)]
    simp [Nat.even_add_one, -Nat.not_even_iff_odd]

/-- The transport of path eigenvectors to a fusion category whose classes are the even
vertices and where the paths of length two count the right multiplication by `I`. -/
theorem exists_natCast_mul_sq_eq_of_equiv {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]
    [IsFusion ℂ C] [Fintype (SimpleClass C)]
    (hnorm : ∀ a : SimpleClass C, squaredNorm ℂ a.out = (FPdim a.out : ℂ) ^ 2) (I : C)
    [Fintype L.PrincipalVertex] (e' : {v : L.PrincipalVertex // Even v.1} ≃ SimpleClass C)
    (hbase : Even L.principalGraph.base.1)
    (hunit : e' ⟨L.principalGraph.base, hbase⟩ = SimpleClass.unit ℂ C)
    (hcount : ∀ a c : {v : L.PrincipalVertex // Even v.1},
      (classVec ((e' a).out ⊗ I) (e' c) : ℕ) =
        ∑ u, L.principalGraph.adj a.1 u * L.principalGraph.adj c.1 u)
    {μ μ' : ℝ} {f w : L.PrincipalVertex → ℝ} (hf1 : f L.principalGraph.base = 1)
    (hf : IsPathEigen L μ f)
    (huf : ∀ g, IsPathEigen L μ g → g L.principalGraph.base = 0 → ∀ v, Even v.1 → g v = 0)
    (hw0 : ∀ v, Even v.1 → 0 < w v) (hw1 : w L.principalGraph.base = 1)
    (hw : IsPathEigen L μ' w)
    (huw : ∀ g, IsPathEigen L μ' g → g L.principalGraph.base = 0 → ∀ v, Even v.1 → g v = 0) :
    ∃ n : L.PrincipalVertex → ℕ,
      (∑ v with Even v.1, f v ^ 2) ^ 2 * (∑ v with Even v.1, (n v : ℝ) * w v) ^ 2 =
        (∑ v with Even v.1, w v ^ 2) ^ 2 := by
  classical
  have hsum : ∀ F : L.PrincipalVertex → ℝ,
      ∑ x, F (e'.symm x).1 = ∑ v with Even v.1, F v := fun F => by
    rw [← e'.sum_comp, Finset.sum_subtype (Finset.univ.filter fun v : L.PrincipalVertex => Even v.1)
      (p := fun v => Even v.1) (F := Subtype.fintype _) (by simp)]
    simp
  have htwo : ∀ (a : {v : L.PrincipalVertex // Even v.1}) (g : L.PrincipalVertex → ℝ),
      ∑ x, (classVec ((e' a).out ⊗ I) x : ℝ) * g (e'.symm x).1 =
        ∑ u, (L.principalGraph.adj a.1 u : ℝ) * ∑ z, (L.principalGraph.adj u z : ℝ) * g z :=
    fun a g => by
      rw [← e'.sum_comp]
      simp only [Equiv.symm_apply_apply, hcount, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rcases eq_or_ne (L.principalGraph.adj a.1 u) 0 with h0 | h0
      · simp [h0]
      rw [← Finset.sum_filter_of_ne (s := Finset.univ)
        (p := fun z : L.PrincipalVertex => Even z.1) fun z _ hz => by
          have hz' : L.principalGraph.adj u z ≠ 0 := fun h => hz (by simp [h])
          have h1 := adj_eq_zero_of_not_next L (v := a.1) (w := u)
          have h2 := adj_eq_zero_of_not_next L (v := u) (w := z)
          by_contra hodd
          have ha := Nat.even_iff.1 a.2
          have hodd' := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hodd)
          have h1' : a.1.1 = u.1 + 1 ∨ u.1 = a.1.1 + 1 := Classical.not_not.1 fun h => h0 (h1 h)
          have h2' : u.1 = z.1 + 1 ∨ z.1 = u.1 + 1 := Classical.not_not.1 fun h => hz' (h2 h)
          omega,
        Finset.sum_subtype (Finset.univ.filter fun v : L.PrincipalVertex => Even v.1)
          (p := fun v => Even v.1) (F := Subtype.fintype _) (by simp)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [L.principalGraph.adj_comm c.1 u]
      ring
  let F : (L.PrincipalVertex → ℝ) → SimpleClass C → ℝ := fun g x => g (e'.symm x).1
  have heig : ∀ {ν : ℝ} {g}, IsPathEigen L ν g →
      ∀ y, ∑ x, (classVec (y.out ⊗ I) x : ℝ) * F g x = ν * F g y := fun {ν g} hg y => by
    obtain ⟨a, rfl⟩ := e'.surjective y
    rw [htwo a g, hg a.1 a.2]
    simp [F]
  have huniq : ∀ {ν : ℝ}, (∀ g, IsPathEigen L ν g → g L.principalGraph.base = 0 →
      ∀ v, Even v.1 → g v = 0) → ∀ G : SimpleClass C → ℝ,
      (∀ y, ∑ x, (classVec (y.out ⊗ I) x : ℝ) * G x = ν * G y) →
      G (SimpleClass.unit ℂ C) = 0 → G = 0 := fun {ν} hu G hG hG0 => by
    let g : L.PrincipalVertex → ℝ := fun v => if hv : Even v.1 then G (e' ⟨v, hv⟩) else 0
    have hgF : ∀ x, g (e'.symm x).1 = G x := fun x => by
      simp only [g, dif_pos (e'.symm x).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    funext x
    rw [← hgF x]
    refine hu g (fun v hv => ?_) ?_ _ (e'.symm x).2
    · rw [← htwo ⟨v, hv⟩ g]
      simp only [hgF, hG, g, dif_pos hv]
    · simp only [g, dif_pos hbase, hunit, hG0]
  have hF1 : ∀ g : L.PrincipalVertex → ℝ, g L.principalGraph.base = 1 →
      F g (SimpleClass.unit ℂ C) = 1 := fun g hg => by
    simp [F, ← hunit, hg]
  obtain ⟨n, hn⟩ := exists_natCast_mul_sq_eq_of_eigen
    hnorm I (hF1 f hf1) (heig hf)
    (huniq huf) (fun x => hw0 _ (e'.symm x).2) (hF1 w hw1) (heig hw) (huniq huw)
  refine ⟨fun v => if hv : Even v.1 then n (e' ⟨v, hv⟩) else 0, ?_⟩
  rw [← hsum fun v => f v ^ 2, ← hsum fun v => w v ^ 2, ← hsum]
  convert hn using 5 with x
  simp [(e'.symm x).2]

/-- **The dimension over the codegree, read from the graph.** Let `f` and a positive `w` be
eigenvectors of the paths of length two on the even vertices of a lattice of finite depth of an
inclusion, with value `1` at the base, for eigenvalues without eigenvectors vanishing there.
Then for some natural multiplicities `(∑ f ^ 2) ^ 2 (∑ n w) ^ 2 = (∑ w ^ 2) ^ 2`. -/
theorem exists_natCast_mul_sq_eq_of_pathEigen {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) [Fintype L.PrincipalVertex]
    {μ μ' : ℝ} {f w : L.PrincipalVertex → ℝ} (hf1 : f L.principalGraph.base = 1)
    (hf : IsPathEigen L μ f)
    (huf : ∀ g, IsPathEigen L μ g → g L.principalGraph.base = 0 → ∀ v, Even v.1 → g v = 0)
    (hw0 : ∀ v, Even v.1 → 0 < w v) (hw1 : w L.principalGraph.base = 1)
    (hw : IsPathEigen L μ' w)
    (huw : ∀ g, IsPathEigen L μ' g → g L.principalGraph.base = 0 → ∀ v, Even v.1 → g v = 0) :
    ∃ n : L.PrincipalVertex → ℕ,
      (∑ v with Even v.1, f v ^ 2) ^ 2 * (∑ v with Even v.1, (n v : ℝ) * w v) ^ 2 =
        (∑ v with Even v.1, w v ^ 2) ^ 2 := by
  classical
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, -⟩ := id h
  obtain ⟨hN, hM, hNM, hidx, hG⟩ := (isPrincipalGraph_iff_isomorphic_tower hT L.principalGraph).2
    (principalGraph_isomorphic_tower h hT)
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin L.PrincipalVertex
  let Γ' : PointedGraph (Fin m) :=
    { adj := fun i j => L.principalGraph.adj (σ.symm i) (σ.symm j)
      adj_comm := fun i j => L.principalGraph.adj_comm _ _
      base := σ L.principalGraph.base }
  have hfd : IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) :=
    ⟨Fin m, inferInstance, Γ', (isPrincipalGraph_iff_isomorphic hG).2
      ⟨σ.symm, σ.symm_apply_apply _, fun _ _ => rfl⟩⟩
  set A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra
  obtain ⟨-, X, hX, hX0⟩ := hG
  obtain ⟨τ, E₀, k, b₀, r, -, -, -, -, -, -, E, b, bs, tr', -, -, -, -, hEN, hEl, hEr, hb, hbs,
    -, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
  obtain ⟨hNN, hNT, -, -⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx
  have hss : ∀ j, IsSemisimpleModule (TensorProduct ℂ ↥A (↥A)ᵐᵒᵖ) (TensorPowerSucc A j) :=
    fun j => (hNN j).1
  have hfus : IsFusion ℂ (EvenBimod A) :=
    isFusion_evenBimod_of_isFiniteDepth N M hN hM hNM hidx hfd
  let V := {v : L.PrincipalVertex // Even v.1}
  have hleft : ∀ v : V, ∃ S, X v.1 = Sum.inl S := fun v => Sum.isLeft_iff.1
    ((isLeft_eq_decide_even hX hX0 v.1).trans (decide_eq_true v.2))
  choose S hS using hleft
  let Z : V → EvenBimod A := fun v =>
    ⟨SubBimodule.obj (S v), isEvenBimodule_subBimoduleObj hss (S v)⟩
  have : ∀ v, Simple (Z v) := fun v =>
    (simple_evenBimod_iff hss (Z v)).2 (hX.simple_obj (hS v))
  have hinj : ∀ v v', Nonempty (Z v ≅ Z v') → v = v' := fun v v' ⟨i⟩ =>
    Subtype.ext (hX.eq_of_iso_obj (hS v) (hS v') ⟨(IsEvenBimodule A).ι.mapIso i⟩)
  have hsurj : ∀ Y : EvenBimod A, Simple Y → ∃ v, Nonempty (Y ≅ Z v) := fun Y hY => by
    obtain ⟨v, S₀, hv, ⟨i⟩⟩ :=
      hX.exists_iso_obj hss Y.property ((simple_evenBimod_iff hss Y).1 hY)
    have hev : Even v.1 := by
      have h2 := isLeft_eq_decide_even hX hX0 v
      rw [hv] at h2
      exact of_decide_eq_true h2.symm
    obtain rfl : S ⟨v, hev⟩ = S₀ := Sum.inl_injective ((hS ⟨v, hev⟩).symm.trans hv)
    exact ⟨⟨v, hev⟩, ⟨(IsEvenBimodule A).isoMk i⟩⟩
  let e' : V ≃ SimpleClass (EvenBimod A) := SimpleClass.equivOfComplete Z hinj hsurj
  let _ : Fintype (SimpleClass (EvenBimod A)) := Fintype.ofEquiv V e'
  have hbase : Even L.principalGraph.base.1 := ⟨0, rfl⟩
  have hunit : e' ⟨L.principalGraph.base, hbase⟩ = SimpleClass.unit ℂ (EvenBimod A) := by
    have := IsFusion.simple_unit ℂ (EvenBimod A)
    refine (SimpleClass.mk_eq_mk_iff (Z ⟨L.principalGraph.base, hbase⟩) (𝟙_ (EvenBimod A))).2 ?_
    have h0 := hX0
    rw [hS ⟨L.principalGraph.base, hbase⟩] at h0
    obtain ⟨i⟩ := nonempty_iso_unit_of_iso_unitSubBimodule h0
    exact ⟨(IsEvenBimodule A).isoMk i⟩
  have : MonoidalPreadditive (EvenBimod A) := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ (EvenBimod A) := IsMultitensor.monoidalLinear
  let : RigidCategory (EvenBimod A) := IsMultitensor.rigidCategory ℂ (EvenBimod A)
  let I : EvenBimod A := ⟨inclusionBimodule A, isEvenBimodule_inclusionBimodule A⟩
  let _ := IsLocallyFinite.toAbelian ℂ (EvenBimod A)
  have hcount : ∀ a c : V, (classVec ((e' a).out ⊗ I) (e' c) : ℕ) =
      ∑ u, L.principalGraph.adj a.1 u * L.principalGraph.adj c.1 u := fun a c => by
    obtain ⟨ia⟩ := SimpleClass.nonempty_out_mk_iso (Z a)
    obtain ⟨ic⟩ := SimpleClass.nonempty_out_mk_iso (Z c)
    let φ : (Z a ⊗ I ⟶ Z c) ≃ₗ[ℂ] ((Z a ⊗ I).obj ⟶ (Z c).obj) :=
      { toFun := fun g => g.hom
        invFun := ObjectProperty.homMk
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [show e' a = SimpleClass.mk (Z a) from rfl, show e' c = SimpleClass.mk (Z c) from rfl,
      classVec_apply, (Linear.homCongr ℂ ic (whiskerRightIso ia I)).finrank_eq,
      finrank_hom_comm_of_isSemisimple, φ.finrank_eq]
    exact finrank_hom_tensor_inclusionBimodule hEN hEl hEr b bs hb hbs hNN hNT hX (hS a) (hS c)
  exact exists_natCast_mul_sq_eq_of_equiv
    (fun a => squaredNorm_eq_FPdim_sq_of_subfactor N M hN hM hNM hidx a.out) I e' hbase hunit
    hcount hf1 hf huf hw0 hw1 hw huw

end FarTopology.Subfactor
