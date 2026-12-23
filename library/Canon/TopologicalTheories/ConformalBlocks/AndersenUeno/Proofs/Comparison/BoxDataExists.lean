/-
The genus-zero data of two modular functors from their inputs on boxes.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BoxTowers
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereGeneration
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereIsotopy

/-!
# Box data from the inputs on boxes

Two modular functors with the same inputs on boxes have comparisons of the spheres all of whose
points carry the box: on a standard sphere cut along a disc beside its points they are the maps of
the combs, so they commute with half turns, twists and changes of the integer, hence with every
morphism.  With one comb for each label this gives the data of the comparison in genus zero.

## Main results

* `FarTopology.ConformalBlocks.exists_standardBoxComparison`: the spheres of boxes, standard ones.
* `FarTopology.ConformalBlocks.exists_boxComparison`: all spheres of boxes.
* `FarTopology.ConformalBlocks.nonempty_boxData`: the data.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

open Combs (HasCombMaps combPoint boxComb_label_point isBoxy_boxComb isAllBox_of_combs)

variable {Λ : Type}

/-- The morphism of standard spheres with one label at all points given by a diffeomorphism and an
integer. -/
def boxesHom (β : Λ) {n : ℕ} (φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n))
    (s : ℤ) : standardLabeled (fun _ : Fin n => β) ⟶ standardLabeled fun _ : Fin n => β :=
  ⟨⟨Quot.mk _ φ, s⟩, Morphism.preservesLabels_of_mk φ rfl fun _ => rfl⟩

/-- Their composites. -/
theorem boxesHom_comp (β : Λ) {n : ℕ}
    (φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)) (s t : ℤ) :
    boxesHom β φ s ≫ boxesHom β ψ t = boxesHom β (φ.trans ψ) (s + t) :=
  Labeled.Hom.ext (Morphism.ext rfl
    ((@Morphism.comp_weight_of_subsingleton _ _ _ (subsingleton_cohomology_standardSphere n) _
      _).trans (add_comm t s)))

variable [LabelSet Λ] [Finite Λ] {β : Λ} {I : ℕ → Type} {edge : ∀ m, I m → I (m + 1) → Prop}
  {out : ∀ m, I m → Λ} {θ : Λ → ℂ} {a b w : ℂ} {V W : BordismB.ModularFunctor Λ}
  {Φ : ∀ m x, V.obj (boxComb β m x) →ₗ[ℂ] W.obj (boxComb β m x)}

omit [Finite Λ] in
/-- The labels along a disc beside a standard sphere of boxes. -/
theorem isPairLabelling_cap {n : ℕ} {c : BlockMap n 0} {G : BlockGlueing n 0 c}
    (hG : IsBlockNumbered G) (μ : Λ) :
    IsPairLabelling (A := boxComb β n μ) (B := boxComb β 0 (LabelSet.dual μ))
      (Z := standardLabeled fun _ : Fin n => β) (a := standardNumbering (n + 1) (Fin.last n))
      (b := standardNumbering 1 0) G :=
  isPairLabelling_block hG (combLabel β n μ) (combLabel β 0 (LabelSet.dual μ)) (fun _ => β)
    (by rw [combLabel_last]; exact combLabel_last β 0 _)
    (fun j => (combLabel_of_lt β n μ (show ((j.castSucc : Fin (n + 1)) : ℕ) < n from j.2)).symm)
    fun j => j.elim0

/-- **The comparison of the standard spheres of boxes**: natural and bijective. -/
theorem exists_standardBoxComparison (hΦ : HasCombMaps β V W Φ)
    (hV : HasBoxInputs β edge out θ a b w V) (hW : HasBoxInputs β edge out θ a b w W) {n : ℕ}
    {c : BlockMap n 0} {R : BlockGlueing n 0 c} (hR : IsBlockNumbered R) (hL : LiftsLeft R) :
    ∃ J : V.obj (standardLabeled fun _ : Fin n => β) →ₗ[ℂ]
        W.obj (standardLabeled fun _ : Fin n => β),
      Function.Bijective J ∧ ∀ f v, J (V.map f v) = W.map f (J v) := by
  classical
  let hμ := fun μ => isPairLabelling_cap (β := β) hR μ
  have hlast : ∀ μ, (boxComb β n μ).label (standardNumbering (n + 1) (Fin.last n)) = μ :=
    boxComb_label_point n
  -- the components are coordinates
  have coord : ∀ U : BordismB.ModularFunctor Λ, Function.Bijective
      (LinearMap.pi fun μ => pairComponent U (hμ μ)) := fun U => by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => eq_zero_of_components _ _ hμ hlast
      fun μ => congrFun hv μ, fun y => ?_⟩
    obtain ⟨z, hz⟩ := exists_forall_components _ _ hμ hlast y
    exact ⟨z, funext hz⟩
  let EV := LinearEquiv.ofBijective _ (coord V)
  let EW := LinearEquiv.ofBijective _ (coord W)
  let T := fun μ => TensorProduct.congr (LinearEquiv.ofBijective _ (hΦ.bijective n μ))
    (LinearEquiv.ofBijective _ (hΦ.bijective 0 (LabelSet.dual μ)))
  let J := (EV.trans (LinearEquiv.piCongrRight T)).trans EW.symm
  have hJ : ∀ μ v, pairComponent W (hμ μ) (J v) =
      TensorProduct.map (Φ n μ) (Φ 0 (LabelSet.dual μ)) (pairComponent V (hμ μ) v) := fun μ v =>
    congrFun (EW.apply_symm_apply ((LinearEquiv.piCongrRight T) (EV v))) μ
  let P : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) → Prop := fun φ =>
    ∀ v, J (V.map (boxesHom β φ 0) v) = W.map (boxesHom β φ 0) (J v)
  -- the half turns
  have half : ∀ (hn : NeZero n) (h2 : 2 ≤ n) (i : Fin n), (i : ℕ) + 1 < n →
      P (halfTurn n h2 i) := fun _ h2 i hi v => by
    have hg := hL i.1 hi
    refine EW.injective (funext fun μ => ?_)
    show pairComponent W (hμ μ) (J (V.map _ v)) = pairComponent W (hμ μ) (W.map _ (J v))
    rw [hJ, pairComponent_natural (hμ μ) (hμ μ) (boxTurnHom β hi μ) (𝟙 _)
        (boxesHom β (halfTurn n h2 i) 0) rfl hg v,
      pairComponent_natural (hμ μ) (hμ μ) (boxTurnHom β hi μ) (𝟙 _)
        (boxesHom β (halfTurn n h2 i) 0) rfl hg (J v),
      hJ, V.map_id, W.map_id]
    have ht := hΦ.turn n i.1 μ
    rw [boxTurn, boxTurn, dif_pos hi, dif_pos hi] at ht
    generalize pairComponent V (hμ μ) v = t
    induction t with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => exact congrArg (· ⊗ₜ[ℂ] Φ 0 (LabelSet.dual μ) q) (ht p)
  -- the twists at the points
  have point : ∀ (hn : NeZero n) (j : Fin n) (k : ℤ), P (pointTurn n j k) := fun _ j k v => by
    have e : boxesHom β (pointTurn n j k) 0 = pointTurnHom (fun _ => β) j k 0 := rfl
    rw [e, hV.turn, hW.turn, map_smul]
  -- the morphisms of integer zero
  have all : ∀ φ, P φ := by
    intro φ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro v
      have e : (boxesHom β φ 0).toMorphism.isotopyClass = (Morphism.id _).isotopyClass :=
        Quot.sound (isotopic_id_standardSphere_zero φ)
      rw [hV.weight _ _ e, hW.weight _ _ e, map_smul]
    · have : NeZero n := ⟨hn.ne'⟩
      induction isWord φ with
      | point j k => exact point _ j k
      | half h2 j hj => exact half _ h2 j hj
      | @comp φ₁ ψ₁ _ _ hp hq =>
        intro v
        have e : boxesHom β φ₁ 0 ≫ boxesHom β ψ₁ 0 = boxesHom β (φ₁.trans ψ₁) 0 :=
          boxesHom_comp β φ₁ ψ₁ 0 0
        rw [← e, map_comp_apply, map_comp_apply, hq, hp]
      | @inv ψ _ hp =>
        intro v
        refine (bijective_map W (boxesHom β ψ 0)).injective ?_
        rw [← hp, ← map_comp_apply, ← map_comp_apply]
        refine (congrArg (fun k => J (V.map k v)) (boxesHom_comp β _ _ 0 0)).trans
          (Eq.trans ?_ (congrArg (fun k => W.map k (J v)) (boxesHom_comp β _ _ 0 0)).symm)
        dsimp only
        have e : Morphism.MarkedDiffeo.trans ⟨ψ.1.symm, ψ.2.symm⟩ ψ =
            ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩ :=
          Morphism.MarkedDiffeo.ext_apply fun p => ψ.1.apply_symm_apply p
        rw [e, hV.weight _ _ rfl, hW.weight _ _ rfl]
        simp
      | @isotopic φ₁ ψ₁ h _ hp =>
        intro v
        have e : boxesHom β φ₁ 0 = boxesHom β ψ₁ 0 :=
          Labeled.Hom.ext (Morphism.ext (Quot.sound h) rfl)
        exact e ▸ hp v
  refine ⟨J.toLinearMap, J.bijective, fun f v => ?_⟩
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  have e : f = boxesHom β φ 0 ≫
      boxesHom β ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩ f.toMorphism.weight := by
    refine Eq.trans ?_ (boxesHom_comp β φ _ 0 _).symm
    rw [zero_add]
    exact Labeled.Hom.ext (Morphism.ext (hφ.symm.trans (congrArg _
      (Morphism.MarkedDiffeo.ext_apply fun _ => rfl))) rfl)
  rw [e, map_comp_apply, map_comp_apply, hV.weight _ _ rfl, hW.weight _ _ rfl, map_smul]
  exact congrArg _ (all φ v)

/-- **The comparison of all spheres of boxes.** -/
theorem exists_boxComparison (hΦ : HasCombMaps β V W Φ)
    (hV : HasBoxInputs β edge out θ a b w V) (hW : HasBoxInputs β edge out θ a b w W)
    (hF : HasBlockFrames) :
    ∃ J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X,
      (∀ X, IsAllBox β X → Function.Bijective (J X)) ∧
      ∀ (X Y : Labeled Λ) (f : X ⟶ Y), IsAllBox β X → IsAllBox β Y →
        ∀ v, J Y (V.map f v) = W.map f (J X v) := by
  classical
  obtain ⟨cP, P, cQ, Q, cR, R, hnum, hlifts, -⟩ := hF
  choose J₀ hJ₀ hnat using fun n =>
    exists_standardBoxComparison hΦ hV hW (hnum n).2.2 (hlifts n).2.2.2
  -- morphisms between standard spheres join equal numbers of points
  have key : ∀ n n' (g : standardLabeled (fun _ : Fin n => β) ⟶
      standardLabeled fun _ : Fin n' => β) v, J₀ n' (V.map g v) = W.map g (J₀ n v) := by
    intro n n' g v
    obtain ⟨φ, -⟩ := Quot.exists_rep g.toMorphism.isotopyClass
    obtain rfl : n = n' := by
      have e : (standardSphere n).points ≃ (standardSphere n').points :=
        φ.1.toEquiv.subtypeEquiv fun x => (φ.2.apply_mem_points_iff x).symm
      exact Fin.equiv_iff_eq.1
        ⟨((standardNumbering n).trans e).trans (standardNumbering n').symm⟩
    exact hnat n g v
  have hto : ∀ X, IsAllBox β X → ∃ n, Nonempty (X ⟶ standardLabeled fun _ : Fin n => β) :=
    fun X hX => by
      have := hX.1.1
      obtain ⟨φ, -⟩ := exists_markedDiffeo_standardSphere hX.1.2 _
        (Fintype.equivFin X.toMarkedSurface.points).symm
      exact ⟨_, ⟨⟨⟨Quot.mk _ φ, 0⟩,
        Morphism.preservesLabels_of_mk φ rfl fun x => (hX.2 x).symm⟩⟩⟩
  choose ν hν using hto
  let F := fun X hX => (hν X hX).some
  let J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X := fun X =>
    if hX : IsAllBox β X then
      (LinearEquiv.ofBijective (W.map (F X hX)).hom.hom (bijective_map W _)).symm.toLinearMap ∘ₗ
        J₀ (ν X hX) ∘ₗ (V.map (F X hX)).hom.hom
    else 0
  have hJ : ∀ X hX v, W.map (F X hX) (J X v) = J₀ (ν X hX) (V.map (F X hX) v) := fun X hX v => by
    simp only [J, dif_pos hX]
    exact LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective (W.map (F X hX)).hom.hom (bijective_map W _)) _
  refine ⟨J, fun X hX => ?_, fun X Y f hX hY v => ?_⟩
  · refine (Function.Bijective.of_comp_iff' (bijective_map W (F X hX)) (J X)).1 ?_
    rw [show (W.map (F X hX) ∘ J X) = (fun v => J₀ (ν X hX) (V.map (F X hX) v)) from
      funext (hJ X hX)]
    exact (hJ₀ _).comp (bijective_map V _)
  · refine (bijective_map W (F Y hY)).injective ?_
    have := isIso_labeledHom (F X hX)
    obtain ⟨g, hg⟩ : ∃ g, f ≫ F Y hY = F X hX ≫ g :=
      ⟨inv (F X hX) ≫ f ≫ F Y hY, (IsIso.hom_inv_id_assoc _ _).symm⟩
    rw [hJ, ← map_comp_apply, ← map_comp_apply, hg, map_comp_apply, map_comp_apply, key, hJ]

/-- **The data of the comparison in genus zero** from two functors with the inputs on boxes. -/
theorem nonempty_boxData [∀ m, Fintype (I m)] [Subsingleton (I 0)]
    (H : IsBoxGraph edge a b (boxScalar β out θ)) (hθ0 : ∀ x, θ x ≠ 0)
    (hθd : ∀ x, θ (LabelSet.dual x) = θ x) (hV : HasBoxInputs β edge out θ a b w V)
    (hW : HasBoxInputs β edge out θ a b w W) (hF : HasBlockFrames) {p : ℕ} (hp : 0 < p)
    (hcover : ∀ x, ∃ m μ, out m μ = x) (hunit : ∃ μ, out p μ = LabelSet.one)
    (hmod : ∀ m m' μ μ', out m μ = out m' μ' → m ≡ m' [MOD p]) :
    Nonempty (BoxData V W β) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_hasCombMaps H hθ0 hθd hV hW hF
  obtain ⟨J, hJ, hnat⟩ := exists_boxComparison hΦ hV hW hF
  -- a number of boxes for each label, that of the unit being the period
  have hlev : ∀ x, ∃ m, (∃ μ, out m μ = x) ∧ (x = LabelSet.one → m = p) := fun x => by
    by_cases hx : x = LabelSet.one
    · exact ⟨p, hx ▸ hunit, fun _ => rfl⟩
    · obtain ⟨m, hm⟩ := hcover x
      exact ⟨m, hm, fun h => absurd h hx⟩
  choose d hd hd1 using hlev
  have hnontriv : ∀ x, Nontrivial (V.obj (boxComb β (d x) x)) ∧
      Nontrivial (W.obj (boxComb β (d x) x)) := fun x => by
    obtain ⟨μ, hμ⟩ := hd x
    have h1 := hV.nontrivial_boxComb hF (d x) μ
    have h2 := hW.nontrivial_boxComb hF (d x) μ
    rw [hμ] at h1 h2
    exact ⟨h1, h2⟩
  have hcard : ∀ m x, (boxComb β m x).toMarkedSurface.points.card = m + 1 := fun m x =>
    ((Fintype.card_coe _).symm.trans (Fintype.card_congr (standardNumbering (m + 1)).symm)).trans
      (Fintype.card_fin _)
  refine ⟨{
    base := J
    base_bijective := hJ
    base_natural := hnat
    schur := fun X q hX T S hT hS hbij => hΦ.exists_eq_smul hX.1 q hX.2 hT hS hbij
    schur_ne := fun X q hX ν ν' hne T hT => ?_
    cluster := fun x => boxComb β (d x) x
    point := fun x => combPoint β (d x) x
    isBoxy := fun x => isBoxy_boxComb _ _
    label_point := fun x => boxComb_label_point _ _
    clusterMap := fun x => Φ (d x) x
    bijective := fun x => hΦ.bijective _ _
    commutes := fun x => ?_
    nontrivial := fun x => (hnontriv x).1
    two_le_card := by rw [hcard, hd1 _ rfl]; omega
    congr_card := fun A q hA hne => ?_ }⟩
  · exact hΦ.eq_zero_of_label_ne hX.1 q
      (fun y hy => (relabel_label_of_ne X q ν hy).trans (hX.2 y hy))
      (fun y hy => (relabel_label_of_ne X q ν' hy).trans (hX.2 y hy))
      (fun e => hne ((relabel_label_self X q ν).symm.trans (e.trans (relabel_label_self X q ν'))))
      hT
  · have := (hnontriv x).2
    have := (hnontriv (LabelSet.dual x)).2
    obtain ⟨Z, c, G, h, hZ⟩ := exists_isPairLabelling (boxComb β (d x) x)
      (boxComb β (d (LabelSet.dual x)) (LabelSet.dual x)) (isBoxy_boxComb _ _).1
      (isBoxy_boxComb _ _).1 (combPoint β _ x) (combPoint β _ (LabelSet.dual x))
      ((boxComb_label_point _ _).trans (congrArg _ (boxComb_label_point _ _)).symm)
    have hall := isAllBox_of_combs h hZ
    exact hΦ.commutesWithFixing h (hJ Z hall).surjective fun k v => hnat Z Z k hall hall v
  · obtain ⟨m, hm⟩ : ∃ m, A.toMarkedSurface.points.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨_, q.2⟩)
    obtain ⟨f, -⟩ := exists_hom_of_isBoxy hA (isBoxy_boxComb (β := β) m (A.label q))
      (boxComb_label_point _ _) (hm.trans (hcard _ _).symm)
    obtain ⟨μ, hμ⟩ := hV.exists_out_eq hF (x := A.label q)
      (bijective_map V f).injective.nontrivial
    obtain ⟨μ', hμ'⟩ := hd (A.label q)
    rw [hm, hcard, hcard, hd1 _ rfl, Nat.add_sub_cancel]
    exact (hmod m _ μ μ' (hμ.trans hμ'.symm)).add_right 1

end FarTopology.ConformalBlocks

end
