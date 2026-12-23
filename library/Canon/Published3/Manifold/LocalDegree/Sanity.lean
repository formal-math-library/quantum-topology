/-
Tests of the local degree of a map between oriented manifolds.
-/
import Canon.Lemmas.SingularHomology.DetectionBoundary
import Canon.Published3.Manifold.LocalDegree
import Canon.Published3.SingularHomology.LocalDegree.Sanity
import Canon.TopManifold.OrientationPreserving.Sanity

/-!
# Tests for the local degree of a map between oriented manifolds

* The local degree may be read in every neighbourhood (`map_eq`).  It exists at isolated points of
  the fibres, it is unique, it depends only on the map near the point, and it is multiplicative.
* It is `1` for the identity, `1` or `-1` for an open embedding, `-1` for a reflection, `0` for the
  map that folds Euclidean space along a hyperplane and `2` for the squaring map of a sphere.  A
  constant map has none.
* Reversing an orientation changes its sign.  A map of Euclidean space preserves orientation on an
  open set if it is continuous and injective there with the local degree `1`.
* For maps of a sphere to itself it is the local degree of `Published3.LocalDegreeData`.
-/

namespace Published3.HasLocalDegreeSanity

open AlgebraicTopology Set TopManifold Topology

section General

variable {n : ℕ} {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {μ : ROrientation ℤ n M} {ν : ROrientation ℤ n N} {ρ : ROrientation ℤ n P} {f : M → N}
  {g : N → P} {x : M} {a b : ℤ}

omit [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] in
/-- The maps of local homology compose. -/
theorem map_map {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hh : ∀ x, h x = g (f x)) {x : X} {y : Y} {z : Z}
    (hf : MapsTo f {x}ᶜ {y}ᶜ) (hg : MapsTo g {y}ᶜ {z}ᶜ) (hx : MapsTo h {x}ᶜ {z}ᶜ)
    (α : homologyAlong ℤ {x} n) :
    (relativeHomology.map ℤ g (subset_univ {y}ᶜ) (subset_univ {z}ᶜ) (mapsTo_univ _ _) hg n).hom
        ((relativeHomology.map ℤ f (subset_univ {x}ᶜ) (subset_univ {y}ᶜ) (mapsTo_univ _ _) hf
          n).hom α) =
      (relativeHomology.map ℤ h (subset_univ {x}ᶜ) (subset_univ {z}ᶜ) (mapsTo_univ _ _) hx
        n).hom α := by
  obtain rfl : h = g.comp f := ContinuousMap.ext hh
  exact (congrArg (fun φ => φ.hom α) (relativeHomology.map_comp ℤ f g (subset_univ {x}ᶜ)
    (subset_univ {y}ᶜ) (subset_univ {z}ᶜ) (mapsTo_univ _ _) hf (mapsTo_univ _ _) hg n)).symm

/-- **The local degree read in any chart.**  Let `f` have the local degree `a` at the point `c q`,
for an open embedding `c` of a space `W`.  If `h = f ∘ c` is continuous and takes the value `h q`
only at `q`, then `h_*` carries the class that goes to `μ_(c q)` to `a ν_(f (c q))`. -/
theorem map_eq [T1Space M] {W : Type} [TopologicalSpace W] {c : W → M} (hc : IsOpenEmbedding c)
    {q : W} (hf : HasLocalDegree μ ν f (c q) a) (h : C(W, N)) (hh : ∀ w, h w = f (c w))
    (hq : MapsTo h {q}ᶜ {f (c q)}ᶜ) {β : homologyAlong ℤ {q} n}
    (hβ : (homologyAlong.map ℤ c hc.continuous hc.injective q n).hom β = (μ.toFun (c q)).val) :
    (relativeHomology.map ℤ h (subset_univ {q}ᶜ) (subset_univ {f (c q)}ᶜ) (mapsTo_univ _ _) hq
      n).hom β =
      a • (ν.toFun (f (c q))).val := by
  obtain ⟨U, ⟨p, hp⟩, hU, hpU, α, hUo, hpx, hα, hα'⟩ := hf
  dsimp only at hpx
  subst hpx
  have : T1Space W := hc.isEmbedding.t1Space
  have hO : IsOpen (c ⁻¹' U) := hUo.preimage hc.continuous
  let k : (c ⁻¹' U) → U := fun w => ⟨c w.1, w.2⟩
  have hk : Continuous k := (hc.continuous.comp continuous_subtype_val).subtype_mk _
  have hki : Function.Injective k := fun v w h =>
    Subtype.ext (hc.injective (congrArg Subtype.val h))
  obtain ⟨γ, rfl⟩ := (homologyAlong.bijective_map ℤ _ hO.isOpenEmbedding_subtypeVal ⟨q, hp⟩ n).2 β
  have hγ : (homologyAlong.map ℤ k hk hki ⟨q, hp⟩ n).hom γ = α := by
    refine (homologyAlong.bijective_map ℤ _ hUo.isOpenEmbedding_subtypeVal ⟨c q, hp⟩ n).1 ?_
    exact
      (homologyAlong.map_map ℤ k hk hki _ continuous_subtype_val Subtype.val_injective _ n γ).trans
      ((homologyAlong.map_map ℤ _ continuous_subtype_val Subtype.val_injective c hc.continuous
        hc.injective ⟨q, hp⟩ n γ).symm.trans (hβ.trans hα.symm))
  rw [← hα', ← hγ]
  exact relativeHomology.map_map_eq_map_map ℤ _ _ _ _ (ContinuousMap.ext fun w => hh w.1)
    _ _ _ _ _ _ _ _ _ _ _ _ n γ

/-- **Existence.**  A map that is continuous on an open set and takes the value `f x` there only at
`x` has a local degree at `x`. -/
theorem exists_hasLocalDegree [T1Space M] (μ : ROrientation ℤ n M) (ν : ROrientation ℤ n N)
    {U : Set M} (hU : IsOpen U) (hx : x ∈ U) (hf : ContinuousOn f U)
    (hfx : ∀ y ∈ U, f y = f x → y = x) :
    ∃ a, HasLocalDegree μ ν f x a := by
  have hp : MapsTo (U.domRestrict f) {⟨x, hx⟩}ᶜ {f x}ᶜ := fun y hy h =>
    hy (Subtype.ext (hfx y.1 y.2 h))
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩ n).2
    (μ.toFun x).val
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    ((ν.toFun (f x)).span_eq_top ▸ Submodule.mem_top :
    (relativeHomology.map ℤ ⟨U.domRestrict f, hf.domRestrict⟩ (subset_univ {⟨x, hx⟩}ᶜ)
      (subset_univ {f x}ᶜ) (mapsTo_univ _ _) hp n).hom α ∈ _)
  exact ⟨a, U, ⟨x, hx⟩, hf.domRestrict, hp, α, hU, rfl, hα, ha.symm.trans (int_smul_eq_zsmul _ a _)⟩

/-- **Uniqueness.**  A map to a manifold has at most one local degree at a point. -/
theorem eq_of_hasLocalDegree [T1Space M] [T1Space N]
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))) (hx : f x ∈ e.source)
    (ha : HasLocalDegree μ ν f x a) (hb : HasLocalDegree μ ν f x b) : a = b := by
  obtain ⟨U, p, hf, hp, α, hU, rfl, hα, hα'⟩ := id ha
  have h := map_eq hU.isOpenEmbedding_subtypeVal hb ⟨U.domRestrict f, hf⟩ (fun _ => rfl) hp hα
  obtain ⟨κ, hκ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e hx
    finrank_euclideanSpace_fin
  refine ((span_singleton_eq_top_iff_bijective_smul hκ _).1 (ν.toFun (f p)).span_eq_top).1 ?_
  exact (int_smul_eq_zsmul _ a _).trans (hα'.symm.trans (h.trans (int_smul_eq_zsmul _ b _).symm))

/-- **Composites.**  The local degrees of composite maps multiply. -/
theorem HasLocalDegree.comp [T1Space M] [T1Space N] (hf : HasLocalDegree μ ν f x a)
    (hg : HasLocalDegree ν ρ g (f x) b) : HasLocalDegree μ ρ (g ∘ f) x (a * b) := by
  obtain ⟨U, ⟨x, hx⟩, hfc, hfx, α, hU, rfl, hα, hα'⟩ := id hf
  obtain ⟨V, ⟨y, hy⟩, hgc, hgy, β, hV, hyx, hβ, hβ'⟩ := hg
  dsimp only at hyx
  subst hyx
  have hW : IsOpen (U ∩ f ⁻¹' V) :=
    (continuousOn_iff_continuous_domRestrict.2 hfc).isOpen_inter_preimage hU hV
  have hxW : x ∈ U ∩ f ⁻¹' V := ⟨hx, hy⟩
  have hfW : Continuous ((U ∩ f ⁻¹' V).domRestrict f) :=
    hfc.comp (continuous_inclusion inter_subset_left)
  let k : C(↥(U ∩ f ⁻¹' V), V) := ⟨fun w => ⟨f w, w.2.2⟩, hfW.subtype_mk _⟩
  have hk : MapsTo k {⟨x, hxW⟩}ᶜ {⟨f x, hy⟩}ᶜ := fun w hw h =>
    hfx (x := ⟨w.1, w.2.1⟩) (fun h' => hw (Subtype.ext (congrArg (fun u : U => u.1) h')))
      (congrArg Subtype.val h)
  obtain ⟨γ, hγ⟩ :=
    (homologyAlong.bijective_map ℤ _ hW.isOpenEmbedding_subtypeVal ⟨x, hxW⟩ n).2 (μ.toFun x).val
  have hδ : (relativeHomology.map ℤ k (subset_univ {⟨x, hxW⟩}ᶜ) (subset_univ {⟨f x, hy⟩}ᶜ)
      (mapsTo_univ _ _) hk n).hom γ = a • β := by
    refine (homologyAlong.bijective_map ℤ _ hV.isOpenEmbedding_subtypeVal ⟨f x, hy⟩ n).1 ?_
    rw [map_zsmul]
    have h₁ := map_eq hW.isOpenEmbedding_subtypeVal hf ⟨(U ∩ f ⁻¹' V).domRestrict f, hfW⟩
      (fun _ => rfl) (fun w hw h => hk hw (Subtype.ext h)) hγ
    exact (map_map (fun _ => rfl) hk _ _ γ).trans (h₁.trans (congrArg (a • ·) hβ.symm))
  refine ⟨U ∩ f ⁻¹' V, ⟨x, hxW⟩, hgc.comp k.continuous, hgy.comp hk, γ, hW, rfl, hγ, ?_⟩
  refine (map_map (g := ⟨V.domRestrict g, hgc⟩) (fun _ => rfl) hk hgy _ γ).symm.trans ?_
  rw [hδ, map_zsmul, mul_smul]
  exact congrArg (a • ·) hβ'

/-- For a continuous map `f` that takes the value `f x` only at `x`, the local degree at `x` is `a`
exactly when `f_* μ_x = a ν_(f x)`. -/
theorem hasLocalDegree_iff [T1Space M] (h : C(M, N)) (hx : MapsTo h {x}ᶜ {h x}ᶜ) :
    HasLocalDegree μ ν h x a ↔
      (relativeHomology.map ℤ h (subset_univ {x}ᶜ) (subset_univ {h x}ᶜ) (mapsTo_univ _ _) hx n).hom
        (μ.toFun x).val = a • (ν.toFun (h x)).val := by
  have hid : (homologyAlong.map ℤ (id : M → M) continuous_id Function.injective_id x n).hom
      (μ.toFun x).val = (μ.toFun x).val :=
    homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) (fun y => (μ.toFun y).val) x
  refine ⟨fun hf => map_eq (c := id) IsOpenEmbedding.id hf h (fun _ => rfl) hx hid, fun hf => ?_⟩
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ isOpen_univ.isOpenEmbedding_subtypeVal
    (⟨x, mem_univ x⟩ : (univ : Set M)) n).2 (μ.toFun x).val
  refine ⟨univ, ⟨x, mem_univ x⟩, h.continuous.comp continuous_subtype_val,
    fun y hy => hx fun h' => hy (Subtype.ext h'), α, isOpen_univ, rfl, hα, ?_⟩
  rw [← hf, ← hα]
  exact (map_map (f := ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl)
    (fun y hy h' => hy (Subtype.ext h')) hx _ α).symm

/-- **Value.**  The identity has the local degree `1`. -/
theorem hasLocalDegree_id [T1Space M] (μ : ROrientation ℤ n M) (x : M) :
    HasLocalDegree μ μ id x 1 := by
  refine (hasLocalDegree_iff (ContinuousMap.id M) fun _ h => h).2 ?_
  rw [one_smul]
  exact homologyAlong.map_eq_of_eq_id ℤ id continuous_id Function.injective_id (fun _ => rfl)
    (fun y => (μ.toFun y).val) x

/-- **Locality.**  Only the values of the map near the point matter. -/
theorem HasLocalDegree.congr {f' : M → N} [T1Space M] (hf : HasLocalDegree μ ν f x a)
    (h : f =ᶠ[𝓝 x] f') : HasLocalDegree μ ν f' x a := by
  obtain ⟨O, hOf, hO, hxO⟩ := eventually_nhds_iff.1 h
  obtain ⟨U, p, hc, hp, -, hU, rfl, -, -⟩ := id hf
  have hc' : Continuous ((U ∩ O).domRestrict f') :=
    (hc.comp (continuous_inclusion inter_subset_left)).congr fun w => hOf w.1 w.2.2
  have hp' : MapsTo ((U ∩ O).domRestrict f') {⟨p, p.2, hxO⟩}ᶜ {f' p}ᶜ := fun w hw h' =>
    hp (x := ⟨w.1, w.2.1⟩) (fun hw' => hw (Subtype.ext (congrArg (fun u : U => u.1) hw')))
      ((hOf w.1 w.2.2).trans (h'.trans (hOf p hxO).symm))
  obtain ⟨γ, hγ⟩ := (homologyAlong.bijective_map ℤ _ (hU.inter hO).isOpenEmbedding_subtypeVal
    ⟨p, p.2, hxO⟩ n).2 (μ.toFun p).val
  refine ⟨U ∩ O, ⟨p, p.2, hxO⟩, hc', hp', γ, hU.inter hO, rfl, hγ, ?_⟩
  have key : ∀ (y : N) (hy : MapsTo ((U ∩ O).domRestrict f') {⟨p, p.2, hxO⟩}ᶜ {y}ᶜ), f p = y →
      (relativeHomology.map ℤ ⟨(U ∩ O).domRestrict f', hc'⟩ (subset_univ {⟨p, p.2, hxO⟩}ᶜ)
        (subset_univ {y}ᶜ) (mapsTo_univ _ _) hy n).hom γ = a • (ν.toFun y).val := by
    rintro _ hy rfl
    exact map_eq (hU.inter hO).isOpenEmbedding_subtypeVal hf ⟨_, hc'⟩
      (fun w => (hOf w.1 w.2.2).symm)
      hy hγ
  exact key _ hp' (hOf p hxO)

/-- **Reversal.**  Reversing the orientation of the source, or of the target, changes the sign of
the local degree. -/
theorem HasLocalDegree.neg {μ' : ROrientation ℤ n M} {ν' : ROrientation ℤ n N}
    (hf : HasLocalDegree μ ν f x a) :
    ((∀ y, (μ'.toFun y).val = -(μ.toFun y).val) → HasLocalDegree μ' ν f x (-a)) ∧
      ((∀ y, (ν'.toFun y).val = -(ν.toFun y).val) → HasLocalDegree μ ν' f x (-a)) := by
  obtain ⟨U, p, hc, hp, α, hU, hpx, hα, hα'⟩ := hf
  refine ⟨fun h => ⟨U, p, hc, hp, -α, hU, hpx, ?_, ?_⟩, fun h => ⟨U, p, hc, hp, α, hU, hpx, hα, ?_⟩⟩
  · rw [map_neg, hα, h]
  · rw [map_neg, hα', neg_zsmul]
  · rw [hα', h, neg_zsmul, zsmul_neg, neg_neg]

/-- **Open embeddings.**  An open embedding into a manifold has the local degree `1` or `-1` at
every point. -/
theorem hasLocalDegree_of_isOpenEmbedding [T1Space M] [T1Space N] (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))) (hx : f x ∈ e.source) :
    HasLocalDegree μ ν f x 1 ∨ HasLocalDegree μ ν f x (-1) := by
  obtain ⟨κ, hκ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e hx
    finrank_euclideanSpace_fin
  have hgen := (span_singleton_apply_eq_top_iff (homologyAlong.map ℤ f hf.continuous hf.injective x
    n).hom (homologyAlong.bijective_map ℤ f hf x n) (μ.toFun x).val).2 (μ.toFun x).span_eq_top
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul
    ((span_singleton_eq_top_iff_bijective_smul hκ _).1 (ν.toFun (f x)).span_eq_top) _).1 hgen
  have h := fun a => hasLocalDegree_iff (μ := μ) (ν := ν) (x := x) (a := a) ⟨f, hf.continuous⟩
    fun y hy h => hy (hf.injective h)
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl ((h 1).2 (hu.trans (int_smul_eq_zsmul _ 1 _)))
  · exact Or.inr ((h (-1)).2 (hu.trans (int_smul_eq_zsmul _ (-1) _)))

end General

section Euclidean

open DoubleModels

variable {n : ℕ} {ν ν' : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))}

/-- **Link.**  A map of Euclidean space preserves orientation on an open set exactly when it is
continuous and injective there and has the local degree `1` at every point. -/
theorem preservesOn_iff {o o' : TopManifold.Orientation n (EuclideanSpace ℝ (Fin n))}
    (hν : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (o.toFun x).val = (ν.toFun x.1).val)
    (hν' : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (o'.toFun x).val = (ν'.toFun x.1).val)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) :
    o.PreservesOn o' f U ↔
      ContinuousOn f U ∧ InjOn f U ∧ ∀ x ∈ U, HasLocalDegree ν ν' f x 1 := by
  have hint : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ manifoldInterior n (EuclideanSpace ℝ (Fin n)) :=
    fun y => by rw [manifoldInterior_euclideanSpace]; trivial
  constructor
  · intro h
    obtain ⟨hm, hc, hi, -⟩ := (Orientation.preservesOn_iff_of_isOpen hU).1 h
    let c : U → ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) := fun u => ⟨u.1, hint u.1⟩
    have hcc : Continuous c := continuous_subtype_val.subtype_mk _
    have hci : Function.Injective c := fun u v huv => Subtype.ext (congrArg (fun w => w.1) huv)
    let g : U → ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) := fun u => ⟨f u.1, hint _⟩
    have hg : Continuous g := hc.comp (hcc.subtype_mk fun u => u.2)
    have hgi : Function.Injective g := fun u v huv => hci (congrArg Subtype.val
      (hi (a₁ := ⟨c u, u.2⟩) (a₂ := ⟨c v, v.2⟩) huv))
    have hf : Continuous (U.domRestrict f) := continuous_subtype_val.comp hg
    have hfi : InjOn f U := fun x hx y hy hxy =>
      congrArg Subtype.val (hgi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))
    refine ⟨continuousOn_iff_continuous_domRestrict.2 hf, hfi, fun x hx => ?_⟩
    obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩ n).2
      (ν.toFun x).val
    refine ⟨U, ⟨x, hx⟩, hf, fun y hy h' => hy (Subtype.ext (hfi y.2 hx h')), α, hU, rfl, hα, ?_⟩
    have hopen : IsOpen (manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
      manifoldInterior_euclideanSpace n ▸ isOpen_univ
    have hcα : (homologyAlong.map ℤ c hcc hci ⟨x, hx⟩ n).hom α = (o.toFun (c ⟨x, hx⟩)).val := by
      refine (homologyAlong.bijective_map ℤ _ hopen.isOpenEmbedding_subtypeVal (c ⟨x, hx⟩) n).1 ?_
      exact (homologyAlong.map_map ℤ c hcc hci _ continuous_subtype_val Subtype.val_injective _ n
        α).trans (hα.trans (hν (c ⟨x, hx⟩)).symm)
    have hgα := PreservesOn.map_eq h hU c hcc hci (fun u => u.2) g hg hgi (fun _ => rfl) ⟨x, hx⟩
      α hcα
    rw [one_zsmul]
    refine Eq.trans ?_ ((congrArg _ hgα).trans (hν' (g ⟨x, hx⟩)))
    exact
      (homologyAlong.map_map ℤ g hg hgi _ continuous_subtype_val Subtype.val_injective _ n α).symm
  · rintro ⟨hc, hi, h⟩
    exact preservesOn_euclidean (ν := fun x => (ν.toFun x).val) (ν' := fun x => (ν'.toFun x).val)
      hν hν' hU (continuousOn_iff_continuous_domRestrict.1 hc)
      (injOn_iff_injective.1 hi) fun v α hα =>
        (map_eq hU.isOpenEmbedding_subtypeVal (h v v.2) ⟨U.domRestrict f, hc.domRestrict⟩
          (fun _ => rfl) (fun w hw h' => hw (Subtype.ext (hi w.2 v.2 h'))) hα).trans (one_zsmul _)

variable [NeZero n]

/-- **Value.**  The reflection in a hyperplane has the local degree `-1`. -/
theorem hasLocalDegree_reflect (ν : ROrientation ℤ n (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : HasLocalDegree ν ν (reflect n) x (-1) := by
  refine (hasLocalDegree_iff ⟨reflect n, continuous_reflect n⟩
    fun y hy h => hy (reflect_injective n h)).2 ?_
  rw [neg_one_zsmul]
  exact ν.map_reflect x

/-- The map that folds Euclidean space along a hyperplane: it takes the absolute value of the first
coordinate. -/
noncomputable def fold (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if i = 0 then |x i| else x i

/-- **Value.**  The folding map has the local degree `0` at the origin. -/
theorem hasLocalDegree_fold (ν : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))) :
    HasLocalDegree ν ν (fold n) 0 0 := by
  have hc : Continuous (fold n) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    split_ifs <;> fun_prop)
  have h0 : ∀ y, fold n y = fold n 0 → y = 0 := fun y hy => by
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hy
    by_cases h : i = 0 <;> simpa [fold, h] using hi
  obtain ⟨a, ha⟩ :=
    exists_hasLocalDegree ν ν isOpen_univ (mem_univ 0) hc.continuousOn fun y _ => h0 y
  have hr : reflect n 0 = 0 := reflect_eq_self rfl
  have hfr : fold n ∘ reflect n = fold n := by
    ext y i
    by_cases h : i = 0
    · simp [fold, h, reflect_apply_zero]
    · simp [fold, h, reflect_apply_of_ne n _ h]
  have h := HasLocalDegree.comp (hasLocalDegree_reflect ν 0) (hr.symm ▸ ha)
  rw [hfr] at h
  have := eq_of_hasLocalDegree (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (mem_univ _)
    h ha
  obtain rfl : a = 0 := by lia
  exact ha

/-- **Non-example.**  A constant map has no local degree. -/
theorem not_hasLocalDegree_const (ν : ROrientation ℤ n (EuclideanSpace ℝ (Fin n)))
    (c x : EuclideanSpace ℝ (Fin n)) (a : ℤ) : ¬ HasLocalDegree ν ν (fun _ => c) x a := by
  rintro ⟨U, p, -, hp, -, hU, rfl, -⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)
  have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin n)) p.1
  obtain ⟨y, hy, hyU⟩ := this.nonempty_of_mem
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds p.2)))
  exact hp (x := ⟨y, hyU⟩) (fun h => hy (congrArg Subtype.val h)) rfl

end Euclidean



section Sphere

open Metric

variable {n : ℕ}

/-- A generator of the homology of the sphere `Sⁿ⁺¹` gives an orientation of the sphere. -/
theorem exists_orientation_sphere (n : ℕ) :
    ∃ (μ : ROrientation ℤ (n + 1) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
      (γ : (singularChainComplexB ℤ
        (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).homology (n + 1)),
      ∀ y, (relativeHomology.fromAbsolute ℤ univ {y}ᶜ (subset_univ _) (n + 1)).hom γ =
        (μ.toFun y).val := by
  obtain ⟨e⟩ := SpherePoint.nonempty_homology_univ_addEquiv (n := n)
  have hγ : Submodule.span ℤ {e.symm 1} = ⊤ := by
    refine eq_top_iff.2 fun z _ => Submodule.mem_span_singleton.2 ⟨e z, e.injective ?_⟩
    refine (congrArg e (int_smul_eq_zsmul _ (e z) (e.symm 1))).trans ?_
    rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one]
  obtain ⟨μ, hμ⟩ := ROrientation.exists_of_isLocallyConsistent
    (fun y => (relativeHomology.fromAbsolute ℤ univ {y}ᶜ (subset_univ _) (n + 1)).hom (e.symm 1))
    (fun y => (span_singleton_apply_eq_top_iff _ (SpherePoint.bijective_fromAbsolute y) _).2 hγ)
    fun x => ⟨univ, isOpen_univ, mem_univ x,
      (relativeHomology.fromAbsolute ℤ univ univᶜ (subset_univ _) (n + 1)).hom (e.symm 1),
      fun y _ =>
        congrArg (fun φ => φ.hom (e.symm 1)) (relativeHomology.fromAbsolute_comp_map_id ℤ
          (subset_univ univᶜ) (subset_univ {y}ᶜ) (mapsTo_univ _ _) _ (n + 1))⟩
  exact ⟨μ, e.symm 1, fun y => (hμ y).symm⟩

/-- **Link.**  For a map of the sphere to itself the local degree is that of `LocalDegreeData`. -/
theorem hasLocalDegree_localDegree
    {μ : ROrientation ℤ (n + 1) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    {γ : (singularChainComplexB ℤ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).homology (n + 1)}
    (hμ : ∀ y, (relativeHomology.fromAbsolute ℤ univ {y}ᶜ (subset_univ _) (n + 1)).hom γ =
      (μ.toFun y).val)
    {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1} (D : LocalDegreeData f x) :
    HasLocalDegree μ μ f x D.localDegree := by
  let i : C(D.source, sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hi : MapsTo i {⟨x, D.mem_source⟩}ᶜ (D.source \ {x}) := fun y hy =>
    ⟨y.2, fun h => hy (Subtype.ext h)⟩
  have hf : MapsTo (D.source.domRestrict f) {⟨x, D.mem_source⟩}ᶜ {f x}ᶜ := fun y hy =>
    (D.mapsTo_sdiff (hi hy)).2
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ D.isOpen_source.isOpenEmbedding_subtypeVal
    ⟨x, D.mem_source⟩ (n + 1)).2 (μ.toFun x).val
  refine ⟨D.source, ⟨x, D.mem_source⟩, f.continuous.comp continuous_subtype_val, hf, α,
    D.isOpen_source, rfl, hα, ?_⟩
  have h := LocalDegreeSanity.hasLocalDegree_localDegree D
    ((relativeHomology.map ℤ i (subset_univ {⟨x, D.mem_source⟩}ᶜ) sdiff_subset (fun y _ => y.2) hi
      (n + 1)).hom α) γ ?_
  · rw [hμ] at h
    have h₁ := relativeHomology.map_comp ℤ i f (subset_univ {⟨x, D.mem_source⟩}ᶜ) sdiff_subset
      sdiff_subset (fun y _ => y.2) hi D.mapsTo D.mapsTo_sdiff (n + 1)
    have h₂ := relativeHomology.map_comp ℤ (f.comp i) (ContinuousMap.id _)
      (subset_univ {⟨x, D.mem_source⟩}ᶜ) sdiff_subset (subset_univ {f x}ᶜ)
      (D.mapsTo.comp fun y _ => y.2) (D.mapsTo_sdiff.comp hi) (mapsTo_univ _ _)
      (fun _ h => h.2) (n + 1)
    rw [h₁] at h₂
    exact (congrArg (fun φ => φ.hom α) h₂).trans h
  · rw [hμ, ← hα]
    exact (congrArg (fun φ => φ.hom α) (relativeHomology.map_comp ℤ i (ContinuousMap.id _)
      (subset_univ {⟨x, D.mem_source⟩}ᶜ) sdiff_subset (subset_univ {x}ᶜ) (fun y _ => y.2) hi
      (mapsTo_univ _ _) (fun _ h => h.2) (n + 1))).symm

/-- **Value.**  The squaring map of a sphere has the local degree `2` at the pole. -/
theorem hasLocalDegree_squareMap (n : ℕ) :
    ∃ μ : ROrientation ℤ (n + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1),
      HasLocalDegree μ μ (SphereSquare.squareMap (n + 1)) (SphereSquare.pole (n + 1)) 2 := by
  obtain ⟨μ, γ, hμ⟩ := exists_orientation_sphere (n + 1)
  let D : LocalDegreeData (SphereSquare.squareMap (n + 1)) (SphereSquare.pole (n + 1)) :=
    ⟨univ, univ, isOpen_univ, isOpen_univ, mem_univ _, mapsTo_univ _ _, fun y _ hy => by
      rw [(SphereSquare.squareMap_eq_pole_iff n _).2 rfl] at hy
      exact (SphereSquare.squareMap_eq_pole_iff n y).1 hy⟩
  exact ⟨μ, LocalDegreeSanity.localDegree_squareMap D ▸ hasLocalDegree_localDegree hμ D⟩

end Sphere

end Published3.HasLocalDegreeSanity
