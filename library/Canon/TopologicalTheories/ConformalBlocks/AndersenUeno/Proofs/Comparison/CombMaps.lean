/-
Schur's lemma on the spheres of boxes from that on the combs.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxSteps
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSpheres
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SpherePairs

/-!
# From combs to spheres of boxes

Maps of the combs which commute with their half turns, one for each last label up to a factor and
none between two labels, give Schur's lemma for all spheres of boxes with one further point.  If
a comparison of the spheres of boxes is natural, these maps commute with every morphism which
fixes the last point.

## Main definitions and results

* `FarTopology.ConformalBlocks.Combs.HasCombMaps`: what is asked of the maps of the combs.
* `FarTopology.ConformalBlocks.Combs.HasCombMaps.eq_zero_of_label_ne`,
  `FarTopology.ConformalBlocks.Combs.HasCombMaps.exists_eq_smul`: Schur's lemma.
* `FarTopology.ConformalBlocks.Combs.HasCombMaps.commutesWithFixing`: the maps commute with fixing
  morphisms.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks.Combs

variable {Λ : Type} {β : Λ}

/-- The last point of a comb. -/
def combPoint (β : Λ) (m : ℕ) (x : Λ) : (boxComb β m x).toMarkedSurface.points :=
  standardNumbering (m + 1) (Fin.last m)

/-- A comb has its last label at the last point. -/
theorem boxComb_label_point (m : ℕ) (x : Λ) : (boxComb β m x).label (combPoint β m x) = x :=
  (standardLabeled_label _ _).trans (combLabel_last β m x)

/-- A comb is a sphere of boxes with one further point. -/
theorem isBoxy_boxComb (m : ℕ) (x : Λ) : IsBoxy β (boxComb β m x) (combPoint β m x) :=
  ⟨isSphere_markedSphere _ _, fun y hy => by
    obtain ⟨j, rfl⟩ := (standardNumbering (m + 1)).surjective y
    refine (standardLabeled_label _ j).trans (combLabel_of_lt β m x (Nat.lt_of_le_of_ne
      (Nat.le_of_lt_succ j.2) fun e => hy ?_))
    show standardNumbering (m + 1) j = standardNumbering (m + 1) (Fin.last m)
    exact congrArg _ (Fin.ext e)⟩

variable [LabelSet Λ] [Finite Λ] (β) (V W : BordismB.ModularFunctor Λ)

/-- **Maps of the combs**: bijective, commuting with the half turns, and the only ones. -/
structure HasCombMaps (Φ : ∀ m x, V.obj (boxComb β m x) →ₗ[ℂ] W.obj (boxComb β m x)) : Prop where
  /-- They are bijective. -/
  bijective : ∀ m x, Function.Bijective (Φ m x)
  /-- They commute with the half turns of boxes. -/
  turn : ∀ m i x v, Φ m x (boxTurn β V m i x v) = boxTurn β W m i x (Φ m x v)
  /-- A map commuting with the half turns is a multiple. -/
  proportional : ∀ m x (T : V.obj (boxComb β m x) →ₗ[ℂ] W.obj (boxComb β m x)),
    (∀ i v, T (boxTurn β V m i x v) = boxTurn β W m i x (T v)) → ∃ k : ℂ, T = k • Φ m x
  /-- None between two last labels. -/
  disjoint : ∀ m x y, x ≠ y → ∀ T : V.obj (boxComb β m x) →ₗ[ℂ] W.obj (boxComb β m y),
    (∀ i v, T (boxTurn β V m i x v) = boxTurn β W m i y (T v)) → T = 0

variable {β V W}
  {Φ : ∀ m x, V.obj (boxComb β m x) →ₗ[ℂ] W.obj (boxComb β m x)}

/-- **A map which commutes with the morphisms fixing a point is carried to one of a comb which
commutes with the half turns.** -/
theorem exists_combTransport {S : MarkedSurface} (hS : IsSphere S) (p : S.points) :
    ∃ (m : ℕ) (F : ∀ l : S.points → Λ, (∀ x, x ≠ p → l x = β) →
        (Labeled.mk S l ⟶ boxComb β m (l p))),
      ∀ l l' hl hl' (T : V.obj (Labeled.mk S l) →ₗ[ℂ] W.obj (Labeled.mk S l')),
        CommutesWithFixing V W S p l l' T →
        ∃ T' : V.obj (boxComb β m (l p)) →ₗ[ℂ] W.obj (boxComb β m (l' p)),
          (∀ v, T' (V.map (F l hl) v) = W.map (F l' hl') (T v)) ∧
          ∀ i v, T' (boxTurn β V m i (l p) v) = boxTurn β W m i (l' p) (T' v) := by
  classical
  have := hS.1
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card S.points = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (@Fintype.card_ne_zero S.points _ ⟨p⟩)
  let e₀ := (Fintype.equivFinOfCardEq hm).symm
  let e : Fin (m + 1) ≃ S.points := (_root_.Equiv.swap (Fin.last m) (e₀.symm p)).trans e₀
  have he : e (Fin.last m) = p := by simp [e]
  obtain ⟨φ, hφ⟩ := exists_markedDiffeo_standardSphere hS.2 _ e
  have hp : φ.1 p = (standardNumbering (m + 1) (Fin.last m)).1 := he ▸ hφ (Fin.last m)
  have hlab : ∀ l : S.points → Λ, (∀ x, x ≠ p → l x = β) →
      Morphism.PreservesLabels (⟨Quot.mk _ φ, 0⟩ : Morphism S (standardSphere (m + 1))) l
        (boxComb β m (l p)).label := fun l hl => by
    refine Morphism.preservesLabels_of_mk φ rfl fun x => ?_
    obtain ⟨j, rfl⟩ := e.surjective x
    refine Eq.trans (congrArg (boxComb β m (l p)).label (Subtype.ext (hφ j) :
      _ = standardNumbering (m + 1) j)) ((standardLabeled_label _ j).trans ?_)
    rcases eq_or_ne j (Fin.last m) with rfl | hj
    · rw [combLabel_last, he]
    · rw [combLabel_of_lt β m _ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
          fun h => hj (Fin.ext h)),
        hl _ fun h => hj (e.injective (h.trans he.symm))]
  refine ⟨m, fun l hl => ⟨_, hlab l hl⟩, fun l l' hl hl' T hT => ?_⟩
  let f : Labeled.mk S l ⟶ boxComb β m (l p) := ⟨_, hlab l hl⟩
  let f' : Labeled.mk S l' ⟶ boxComb β m (l' p) := ⟨_, hlab l' hl'⟩
  have : IsIso f := isIso_labeledHom f
  refine ⟨(W.map f').hom.hom ∘ₗ T ∘ₗ (V.map (inv f)).hom.hom, fun v => ?_,
    fun i v => ?_⟩
  · show W.map f' (T (V.map (inv f) (V.map f v))) = _
    rw [← map_comp_apply, IsIso.hom_inv_id, V.map_id]
    rfl
  show W.map f' (T (V.map (inv f) (boxTurn β V m i (l p) v))) =
    boxTurn β W m i (l' p) (W.map f' (T (V.map (inv f) v)))
  rw [boxTurn, boxTurn]
  split_ifs with hi
  · -- the half turn seen on the surface fixes the point
    let h := halfTurn (m + 1) (by omega) (⟨i, by omega⟩ : Fin (m + 1))
    let ψ : Morphism.MarkedDiffeo S S := (φ.trans h).trans ⟨φ.1.symm, φ.2.symm⟩
    have hψ : ψ.1 p = p := by
      show φ.1.symm (h.1 (φ.1 p)) = p
      rw [hp]
      refine (congrArg φ.1.symm ((halfTurn_apply (m + 1) (by omega) ⟨i, by omega⟩
        (Fin.last m)).trans ?_)).trans ((congrArg φ.1.symm hp.symm).trans
          (φ.1.symm_apply_apply p.1))
      rw [_root_.Equiv.swap_apply_of_ne_of_ne]
      · rfl
      · intro e'
        have := congrArg Fin.val e'
        simp at this
        omega
      · intro e'
        have := congrArg Fin.val e'
        simp [Fin.val_add, Nat.mod_eq_of_lt (show i + 1 < m + 1 by omega),
          show 1 % (m + 1) = 1 from Nat.one_mod_eq_one.2 (by omega)] at this
        omega
    have hpres : ∀ l : S.points → Λ, (∀ x, x ≠ p → l x = β) →
        Morphism.PreservesLabels (⟨Quot.mk _ ψ, 0⟩ : Morphism S S) l l := fun l hl => by
      refine Morphism.preservesLabels_of_mk ψ rfl fun x => ?_
      rcases eq_or_ne x p with rfl | hx
      · exact congrArg l (Subtype.ext hψ)
      · rw [hl x hx]
        exact hl _ fun e =>
          hx (Subtype.ext (ψ.1.injective ((congrArg Subtype.val e).trans hψ.symm)))
    let g : Labeled.mk S l ⟶ Labeled.mk S l := ⟨_, hpres l hl⟩
    let g' : Labeled.mk S l' ⟶ Labeled.mk S l' := ⟨_, hpres l' hl'⟩
    have hg : f ≫ boxTurnHom β hi (l p) = g ≫ f := by
      have e : ψ.trans φ = φ.trans h := Subtype.ext (Diffeomorph.ext fun y =>
          φ.1.apply_symm_apply _)
      refine Labeled.Hom.ext (Morphism.ext ?_ ?_)
      · exact (congrArg (Quot.mk _) e).symm
      · refine (@Morphism.comp_weight_of_subsingleton _ _ _
          (subsingleton_cohomology_standardSphere _) _ _).trans (Eq.trans ?_
          (@Morphism.comp_weight_of_subsingleton _ _ _
            (subsingleton_cohomology_standardSphere _) f.toMorphism g.toMorphism).symm)
        rfl
    have hg' : f' ≫ boxTurnHom β hi (l' p) = g' ≫ f' :=
      Labeled.Hom.ext ((congrArg Labeled.Hom.toMorphism hg : _) :)
    have h1 : boxTurnHom β hi (l p) ≫ inv f = inv f ≫ g := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, hg, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    have e1 : V.map (inv f) (V.map (boxTurnHom β hi (l p)) v) = V.map g (V.map (inv f) v) :=
      (map_comp_apply V _ _ v).symm.trans ((congrArg (fun k => V.map k v) h1).trans
        (map_comp_apply V _ _ v))
    refine (congrArg (fun w => W.map f' (T w)) e1).trans
      ((congrArg (W.map f') (hT ψ hψ g g' rfl rfl _)).trans ?_)
    exact (map_comp_apply W _ _ _).symm.trans
      ((congrArg (fun k => W.map k _) hg'.symm).trans (map_comp_apply W _ _ _))
  · rfl

/-- **No intertwiners between two labels.** -/
theorem HasCombMaps.eq_zero_of_label_ne (hΦ : HasCombMaps β V W Φ) {S : MarkedSurface}
    (hS : IsSphere S) (p : S.points) {l l' : S.points → Λ} (hl : ∀ x, x ≠ p → l x = β)
    (hl' : ∀ x, x ≠ p → l' x = β) (hne : l p ≠ l' p)
    {T : V.obj (Labeled.mk S l) →ₗ[ℂ] W.obj (Labeled.mk S l')}
    (hT : CommutesWithFixing V W S p l l' T) : T = 0 := by
  obtain ⟨m, F, hm⟩ := exists_combTransport (V := V) (W := W) (β := β) hS p
  obtain ⟨T', hf, hturn⟩ := hm l l' hl hl' T hT
  have h0 := hΦ.disjoint m _ _ hne T' hturn
  refine LinearMap.ext fun v => (bijective_map W (F l' hl')).injective ?_
  rw [← hf, h0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **Intertwiners are multiples of one bijection.** -/
theorem HasCombMaps.exists_eq_smul (hΦ : HasCombMaps β V W Φ) {S : MarkedSurface}
    (hS : IsSphere S) (p : S.points) {l : S.points → Λ} (hl : ∀ x, x ≠ p → l x = β)
    {T T₀ : V.obj (Labeled.mk S l) →ₗ[ℂ] W.obj (Labeled.mk S l)}
    (hT : CommutesWithFixing V W S p l l T) (hT₀ : CommutesWithFixing V W S p l l T₀)
    (h₀ : Function.Bijective T₀) : ∃ k : ℂ, T = k • T₀ := by
  obtain ⟨m, F, hm⟩ := exists_combTransport (V := V) (W := W) (β := β) hS p
  obtain ⟨T', hf, hturn⟩ := hm l l hl hl T hT
  obtain ⟨T₀', hf₀, hturn₀⟩ := hm l l hl hl T₀ hT₀
  obtain ⟨k, rfl⟩ := hΦ.proportional m _ T' hturn
  obtain ⟨k₀, rfl⟩ := hΦ.proportional m _ T₀' hturn₀
  have e : ∀ v, k₀ • T v = k • T₀ v := fun v => (bijective_map W (F l hl)).injective (by
    rw [map_smul, map_smul, ← hf, ← hf₀]
    simp [smul_smul, mul_comm])
  by_cases hk₀ : k₀ = 0
  · refine ⟨0, LinearMap.ext fun v => ?_⟩
    have hz : T₀ v = 0 := (bijective_map W (F l hl)).injective (by
      rw [← hf₀, hk₀]
      simp)
    rw [h₀.injective (hz.trans (map_zero T₀).symm)]
    simp
  · refine ⟨k₀⁻¹ * k, LinearMap.ext fun v => ?_⟩
    rw [LinearMap.smul_apply, mul_smul, ← e, inv_smul_smul₀ hk₀]

omit [Finite Λ] in
/-- A glueing of two combs with dual last labels has only boxes. -/
theorem isAllBox_of_combs {m m' : ℕ} {μ : Λ} {Z : Labeled Λ}
    {c : Module.RaySpace (TangentSpace (𝓡 2)
        (sumInl (boxComb β m μ).toMarkedSurface (boxComb β m' (LabelSet.dual μ)).toMarkedSurface
          (combPoint β m μ) : ((boxComb β m μ).toMarkedSurface.union
            (boxComb β m' (LabelSet.dual μ)).toMarkedSurface).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (sumInr (boxComb β m μ).toMarkedSurface (boxComb β m' (LabelSet.dual μ)).toMarkedSurface
          (combPoint β m' (LabelSet.dual μ)) : ((boxComb β m μ).toMarkedSurface.union
            (boxComb β m' (LabelSet.dual μ)).toMarkedSurface).surface.carrier))}
    {G : ((boxComb β m μ).toMarkedSurface.union
        (boxComb β m' (LabelSet.dual μ)).toMarkedSurface).Glueing
      (sumInl _ _ (combPoint β m μ)) (sumInr _ _ (combPoint β m' (LabelSet.dual μ))) c
      Z.toMarkedSurface}
    (h : IsPairLabelling G) (hZ : IsSphere Z.toMarkedSurface) : IsAllBox β Z :=
  h.isAllBox hZ (isBoxy_boxComb m μ).2 (isBoxy_boxComb m' _).2

/-- **The maps of the combs commute with every morphism fixing the last point**, if a natural
comparison of a sphere of boxes made of two combs is surjective. -/
theorem HasCombMaps.commutesWithFixing (hΦ : HasCombMaps β V W Φ) {m m' : ℕ} {μ : Λ}
    [Nontrivial (W.obj (boxComb β m μ))] [Nontrivial (W.obj (boxComb β m' (LabelSet.dual μ)))]
    {Z : Labeled Λ} {c : _}
    {G : ((boxComb β m μ).toMarkedSurface.union
        (boxComb β m' (LabelSet.dual μ)).toMarkedSurface).Glueing
      (sumInl _ _ (combPoint β m μ)) (sumInr _ _ (combPoint β m' (LabelSet.dual μ))) c
      Z.toMarkedSurface}
    (h : IsPairLabelling G)
    {J : V.obj Z →ₗ[ℂ] W.obj Z} (hJs : Function.Surjective J)
    (hJ : ∀ (k : Z ⟶ Z) x, J (V.map k x) = W.map k (J x)) :
    CommutesWithFixing V W _ (combPoint β m μ) (boxComb β m μ).label (boxComb β m μ).label
      (Φ m μ) := by
  classical
  set A := boxComb β m μ
  set B := boxComb β m' (LabelSet.dual μ)
  -- the component is not zero on the vectors of some label
  obtain ⟨u, hu⟩ := exists_ne (0 : W.obj A)
  obtain ⟨w, hw⟩ := exists_ne (0 : W.obj B)
  obtain ⟨z, hz⟩ := surjective_pairComponent (V := W) h (u ⊗ₜ[ℂ] w)
  obtain ⟨x₀, rfl⟩ := hJs z
  obtain ⟨ν, y₀, hy₀⟩ : ∃ ν y, pairComponent W h (J (pairEmbedding V (h.relabel ν) y)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : pairComponent W h ∘ₗ J = 0 := pairEmbedding_ext h fun ν y => hall ν y
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (K := ℂ) hw
    have e : u ⊗ₜ[ℂ] w = 0 := hz.symm.trans (LinearMap.congr_fun h0 x₀)
    have e' := congrArg (contract φ) e
    rw [contract_tmul, map_zero, smul_eq_zero] at e'
    exact e'.elim hφ hu
  obtain ⟨x, y, hxy⟩ : ∃ x y, pairComponent W h
      (J (pairEmbedding V (h.relabel ν) (x ⊗ₜ[ℂ] y))) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy₀ (LinearMap.congr_fun (TensorProduct.ext'
      (g := pairComponent W h ∘ₗ J ∘ₗ pairEmbedding V (h.relabel ν)) (h := 0) hall) y₀)
  obtain ⟨φ, hφ⟩ : ∃ φ, contract φ (pairComponent W h
      (J (pairEmbedding V (h.relabel ν) (x ⊗ₜ[ℂ] y)))) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hxy (eq_of_contract fun φ => (hall φ).trans (map_zero _).symm)
  let T : V.obj (relabel A (combPoint β m μ) ν) →ₗ[ℂ] W.obj A :=
    contract φ ∘ₗ pairComponent W h ∘ₗ J ∘ₗ pairEmbedding V (h.relabel ν) ∘ₗ
      (TensorProduct.mk ℂ _ _).flip y
  have hT : CommutesWithFixing V W A.toMarkedSurface (combPoint β m μ)
      (relabel A (combPoint β m μ) ν).label A.label T := fun σ hσ f f' hf hf' x' => by
    obtain ⟨k, hk⟩ := exists_gluedHom (h.relabel ν) (h.relabel ν) f (𝟙 _)
      (mapsPoint_of_mk σ (congrArg Morphism.isotopyClass hf).symm hσ) (mapsPoint_id _ _)
    have hk' : G.IsGluedMorphism G (Morphism.sum f'.toMorphism
        (Morphism.id B.toMarkedSurface)) k.toMorphism :=
      (congrArg (fun m => G.IsGluedMorphism G (Morphism.sum m (Morphism.id B.toMarkedSurface))
        k.toMorphism) (hf'.trans hf.symm)).mpr hk
    have e : V.map k (pairEmbedding V (h.relabel ν) (x' ⊗ₜ y)) =
        pairEmbedding V (h.relabel ν) (V.map f x' ⊗ₜ y) := by
      refine (pairEmbedding_natural (h.relabel ν) (h.relabel ν) f (𝟙 _) k rfl hk _).trans ?_
      refine congrArg _ ((TensorProduct.map_tmul _ _ _ _).trans ?_)
      rw [V.map_id]
      rfl
    show contract φ (pairComponent W h
        (J (pairEmbedding V (h.relabel ν) (V.map f x' ⊗ₜ y)))) =
      W.map f' (contract φ (pairComponent W h
        (J (pairEmbedding V (h.relabel ν) (x' ⊗ₜ y)))))
    rw [← e, hJ, pairComponent_natural h h f' (𝟙 _) k rfl hk', W.map_id]
    exact contract_map _ _ _
  have hν : ∀ y, y ≠ combPoint β m μ → (relabel A (combPoint β m μ) ν).label y = β :=
    fun y hy => (relabel_label_of_ne A _ ν hy).trans ((isBoxy_boxComb m μ).2 y hy)
  -- so the label is the old one and the map a non-zero multiple of the map of the comb
  have hlab : (relabel A (combPoint β m μ) ν).label = A.label := by
    by_contra hne
    refine hφ (LinearMap.congr_fun (hΦ.eq_zero_of_label_ne (isSphere_markedSphere _ _) _ hν
      (isBoxy_boxComb m μ).2 (fun e => hne (funext fun y => ?_)) hT) x)
    by_cases hy : y = combPoint β m μ
    · exact hy ▸ e
    · exact (hν y hy).trans ((isBoxy_boxComb m μ).2 y hy).symm
  have key : ∀ (l : A.toMarkedSurface.points → Λ) (e : l = A.label)
      (T : V.obj (Labeled.mk A.toMarkedSurface l) →ₗ[ℂ] W.obj A),
      CommutesWithFixing V W A.toMarkedSurface (combPoint β m μ) l A.label T → T ≠ 0 →
      CommutesWithFixing V W A.toMarkedSurface (combPoint β m μ) A.label A.label (Φ m μ) := by
    rintro l rfl T hT hne
    have hturn : ∀ i v, T (boxTurn β V m i μ v) = boxTurn β W m i μ (T v) := fun i v => by
      unfold boxTurn
      split_ifs with hi
      · refine hT (halfTurn (m + 1) (by omega) ⟨i, by omega⟩) ?_ (boxTurnHom β hi μ)
          (boxTurnHom β hi μ) rfl rfl v
        refine (halfTurn_apply (m + 1) (by omega) ⟨i, by omega⟩ (Fin.last m)).trans ?_
        rw [_root_.Equiv.swap_apply_of_ne_of_ne]
        · rfl
        · intro e'
          have := congrArg Fin.val e'
          simp at this
          omega
        · intro e'
          have := congrArg Fin.val e'
          simp [Fin.val_add, Nat.mod_eq_of_lt (show i + 1 < m + 1 by omega),
            show 1 % (m + 1) = 1 from Nat.one_mod_eq_one.2 (by omega)] at this
          omega
      · rfl
    obtain ⟨k, rfl⟩ := hΦ.proportional m μ T hturn
    have hk : k ≠ 0 := fun hk => hne (by
      rw [hk]
      exact zero_smul ℂ _)
    intro σ hσ f f' hf hf' v
    refine smul_right_injective _ hk ?_
    show k • Φ m μ (V.map f v) = k • W.map f' (Φ m μ v)
    exact (hT σ hσ f f' hf hf' v).trans (map_smul _ _ _)
  exact key _ hlab T hT fun hT0 => hφ (LinearMap.congr_fun hT0 x)

end FarTopology.ConformalBlocks.Combs
