import Canon.TangleGeneral.Descent.Proofs.Faces
import Canon.TangleGeneral.Local.Proofs.Singular

/-!
# The theories over the simplices of planes form a Kan fibration

For a target, theories given on the faces of a horn of a simplex of planes agree on the common
faces, so give a map out of the union of the parts of these faces, which extends to the simplex
as this union is local in it.  So the theories over the simplices of planes are a Kan fibration
over the singular simplices of planes: they are carried along paths of planes.

## Main results

* `TangleGeneral.Descent.fibration_proj`: the projection is a Kan fibration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} {c : HigherBord.IntN (e + n) ⟶ Z}

/-- The map of a theory over a simplex, read over an equal simplex. -/
def Simplex.mapAt {L : SimplexCategoryᵒᵖ} (x : Simplex (r := r) c L)
    {s : (planeSimplices r e n).obj L} (h : x.base = s) : simplexLabels s ⟶ Z :=
  act (𝟙 L) (show (planeSimplices r e n).map (𝟙 L) x.base = s by simp [h]) ≫ x.map

/-- The map read over an equal simplex restricts to the fixed map. -/
theorem Simplex.emptyAlong_mapAt {L : SimplexCategoryᵒᵖ} (x : Simplex (r := r) c L)
    {s : (planeSimplices r e n).obj L} (h : x.base = s) :
    emptyAlong r e n s ≫ x.mapAt h = tensorFst _ _ ≫ c := by
  subst h
  rw [Simplex.mapAt, act_id, Category.id_comp, x.map_base]

/-- The map of a pulled theory. -/
theorem Simplex.mapAt_pull {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (x : Simplex (r := r) c L)
    {y : Simplex (r := r) c L'} (hy : y = Simplex.pull θ x) {s : (planeSimplices r e n).obj L}
    {s' : (planeSimplices r e n).obj L'} (hx : x.base = s) (hy' : y.base = s')
    (h : (planeSimplices r e n).map θ s = s') : act θ h ≫ x.mapAt hx = y.mapAt hy' := by
  subst hy hx hy'
  simp only [Simplex.mapAt, act_id, Category.id_comp]
  exact (congrArg (act θ h ≫ ·) (Category.id_comp _)).trans (Category.id_comp _).symm

/-- Operators act on tangles by composites. -/
theorem act_act_apply {m : ℕ} {p q : SimplexCategory} (σ : q ⟶ ⦋m⦌) (τ : p ⟶ q) (ρ : p ⟶ ⦋m⦌)
    (hρ : τ ≫ σ = ρ) {s : (planeSimplices r e n) _⦋m⦌}
    (hs : (planeSimplices r e n).map τ.op ((planeSimplices r e n).map σ.op s) =
      (planeSimplices r e n).map ρ.op s)
    {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : ((simplexLabels ((planeSimplices r e n).map ρ.op s)).obj K).obj l) :
    ((act σ.op rfl).app K).app l (((act τ.op hs).app K).app l y) =
      ((act ρ.op rfl).app K).app l y := by
  subst hρ
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (act_comp σ.op τ.op rfl hs (s'' := (planeSimplices r e n).map (τ ≫ σ).op s) rfl) K) l) y

/-- An operator avoids a vertex other than `i`. -/
def Avoids {m : ℕ} (i : Fin (m + 1)) {q : SimplexCategory} (σ : q ⟶ ⦋m⦌) : Prop :=
  ∃ j, j ≠ i ∧ ∀ k, σ.toOrderHom k ≠ j

/-- An operator with values in one which avoids a vertex avoids it. -/
theorem Avoids.comp {m : ℕ} {i : Fin (m + 1)} {p q : SimplexCategory} {σ : q ⟶ ⦋m⦌}
    (h : Avoids i σ) (τ : p ⟶ q) : Avoids i (τ ≫ σ) :=
  h.imp fun _ hj ↦ ⟨hj.1, fun k ↦ hj.2 (τ.toOrderHom k)⟩

section Horn

variable {m : ℕ} {i : Fin (m + 1)} {s : (planeSimplices r e n) _⦋m⦌}
  (f : ∀ {q : SimplexCategory} (σ : q ⟶ ⦋m⦌), Avoids i σ →
    (simplexLabels ((planeSimplices r e n).map σ.op s) ⟶ Z))
  (hf : ∀ {q : SimplexCategory} (σ : q ⟶ ⦋m⦌) (hσ : Avoids i σ),
    emptyAlong r e n _ ≫ f σ hσ = tensorFst _ _ ≫ c)
  (hff : ∀ {p q : SimplexCategory} (σ : q ⟶ ⦋m⦌) (τ : p ⟶ q) (ρ : p ⟶ ⦋m⦌), τ ≫ σ = ρ →
    ∀ (hσ : Avoids i σ) (hρ : Avoids i ρ) (hs : (planeSimplices r e n).map τ.op
      ((planeSimplices r e n).map σ.op s) = (planeSimplices r e n).map ρ.op s),
        act τ.op hs ≫ f σ hσ = f ρ hρ)

include hf in
/-- The compatible maps send empty tangles to the fixed map. -/
theorem apply_of_empty {q : SimplexCategory} (σ : q ⟶ ⦋m⦌) (hσ : Avoids i σ)
    {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : ((simplexLabels ((planeSimplices r e n).map σ.op s)).obj K).obj l)
    (hy : (LabelledSimplex.toPBordSimplex (a := pathStart _) y.1).M = ∅) :
    ((f σ hσ).app K).app l y =
      (c.app K).app l (LabelledSimplex.toPBordSimplex (a := pathStart _) y.1).I := by
  have he := NatTrans.congr_app (NatTrans.congr_app (hf σ hσ) K) l
  refine (congrArg (((f σ hσ).app K).app l) (?_ : y = ((emptyAlong r e n
    ((planeSimplices r e n).map σ.op s)).app K).app l
      (show ((HigherBord.IntN (e + n) ⋙ tensorRight (SSet.stdSimplex.obj q)).obj K).obj l from
        ((LabelledSimplex.toPBordSimplex (a := pathStart _) y.1).I, y.2)))).trans
    (ConcreteCategory.congr_hom he _)
  exact Prod.ext (LabelledSimplex.eq_empty _ hy) rfl

include hf hff in
/-- Compatible maps on two faces agree where these meet. -/
theorem apply_eq_apply {a b : Finset (Fin (m + 1))} (ha : a.Nonempty) (hb : b.Nonempty)
    (hσ : Avoids i (faceHom a ha)) (hσ' : Avoids i (faceHom b hb))
    {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {y : ((simplexLabels ((planeSimplices r e n).map (faceHom a ha).op s)).obj K).obj l}
    {y' : ((simplexLabels ((planeSimplices r e n).map (faceHom b hb).op s)).obj K).obj l}
    (h : ((act (faceHom a ha).op rfl).app K).app l y =
      ((act (faceHom b hb).op rfl).app K).app l y') :
    ((f (faceHom a ha) hσ).app K).app l y = ((f (faceHom b hb) hσ').app K).app l y' := by
  by_cases hy : (LabelledSimplex.toPBordSimplex (a := pathStart _) y.1).M = ∅
  · have hy' : (LabelledSimplex.toPBordSimplex (a := pathStart _) y'.1).M = ∅ :=
      ((congrArg (fun w ↦ (LabelledSimplex.toPBordSimplex (a := pathStart (planesAlong s))
        (Prod.fst w)).M) h :)).symm.trans hy
    refine (apply_of_empty f hf _ hσ y hy).trans
      (Eq.trans ?_ (apply_of_empty f hf _ hσ' y' hy').symm)
    exact congrArg _ (congrArg (fun w ↦ (LabelledSimplex.toPBordSimplex
      (a := pathStart (planesAlong s)) (Prod.fst w)).I) h :)
  · set z := ((act (faceHom a ha).op rfl).app K).app l y with hz
    have hza := (mem_piece_act ha rfl y).resolve_left hy
    have hzb := (mem_piece_act hb rfl y').resolve_left fun hy' ↦ hy
      (((congrArg (fun w ↦ (LabelledSimplex.toPBordSimplex (a := pathStart (planesAlong s))
        (Prod.fst w)).M) h :)).trans hy')
    rw [← h] at hzb
    rw [← hz] at hza
    have hab : (a ∩ b).Nonempty := ⟨_, Finset.mem_inter.2 ⟨hza.2 0, hzb.2 0⟩⟩
    obtain ⟨y'', hy''⟩ := exists_act_eq hab rfl z (fun q j hj ↦
      (Decidable.not_and_iff_or_not.1 fun hj' ↦ hj (Finset.mem_inter.2 hj')).elim
        (hza.1 q j) (hzb.1 q j)) fun k ↦ Finset.mem_inter.2 ⟨hza.2 k, hzb.2 k⟩
    have hsub : ∀ k, (faceHom (a ∩ b) hab).toOrderHom k ∈ a ∩ b := fun k ↦
      Finset.orderEmbOfFin_mem (a ∩ b) (Nat.sub_add_cancel hab.card_pos).symm k
    have hρ : Avoids i (faceHom (a ∩ b) hab) := by
      obtain ⟨τ, hτ⟩ := exists_comp_faceHom ha (faceHom (a ∩ b) hab)
        fun k ↦ (Finset.mem_inter.1 (hsub k)).1
      exact hτ ▸ hσ.comp τ
    have key : ∀ (a' : Finset (Fin (m + 1))) (ha' : a'.Nonempty)
        (hσ' : Avoids i (faceHom a' ha'))
        (w : ((simplexLabels ((planeSimplices r e n).map (faceHom a' ha').op s)).obj K).obj l)
        (_ : ∀ k, (faceHom (a ∩ b) hab).toOrderHom k ∈ a'),
        ((act (faceHom a' ha').op rfl).app K).app l w = z →
          ((f (faceHom a' ha') hσ').app K).app l w =
            ((f (faceHom (a ∩ b) hab) hρ).app K).app l y'' := by
      intro a' ha' hσ' w hsub' hw
      obtain ⟨τ, hτ⟩ := exists_comp_faceHom ha' (faceHom (a ∩ b) hab) hsub'
      have hs : (planeSimplices r e n).map τ.op
          ((planeSimplices r e n).map (faceHom a' ha').op s) =
            (planeSimplices r e n).map (faceHom (a ∩ b) hab).op s := by
        rw [← hτ]
        simp
      obtain rfl : ((act τ.op hs).app K).app l y'' = w := injective_act_faceHom ha' rfl
        ((act_act_apply (faceHom a' ha') τ _ hτ hs y'').trans (hy''.trans hw.symm))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (hff (faceHom a' ha') τ (faceHom (a ∩ b) hab) hτ hσ' hρ hs) K) l) y''
    exact (key a ha hσ y (fun k ↦ (Finset.mem_inter.1 (hsub k)).1) rfl).trans
      (key b hb hσ' y' (fun k ↦ (Finset.mem_inter.1 (hsub k)).2) h.symm).symm

/-- The value prescribed by compatible maps at a tangle over the horn. -/
def HornValue {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((simplexLabels s).obj K).obj l) (w : (Z.obj K).obj l) : Prop :=
  ((LabelledSimplex.toPBordSimplex (a := pathStart (planesAlong s)) z.1).M = ∅ ∧
    (c.app K).app l (LabelledSimplex.toPBordSimplex (a := pathStart (planesAlong s)) z.1).I = w) ∨
  ∃ (a : Finset (Fin (m + 1))) (ha : a.Nonempty) (hσ : Avoids i (faceHom a ha))
    (y : ((simplexLabels ((planeSimplices r e n).map (faceHom a ha).op s)).obj K).obj l),
    ((act (faceHom a ha).op rfl).app K).app l y = z ∧
      ((f (faceHom a ha) hσ).app K).app l y = w

include hf hff in
/-- The prescribed value is unique. -/
theorem HornValue.unique {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {z : ((simplexLabels s).obj K).obj l} {w w' : (Z.obj K).obj l}
    (hw : HornValue (c := c) f z w) (hw' : HornValue (c := c) f z w') : w = w' := by
  rcases hw with ⟨hz, rfl⟩ | ⟨a, ha, hσ, y, rfl, rfl⟩
  · rcases hw' with ⟨-, rfl⟩ | ⟨b, hb, hσ', y', rfl, rfl⟩
    · rfl
    · exact (apply_of_empty f hf _ hσ' y' hz).symm
  · rcases hw' with ⟨hz, rfl⟩ | ⟨b, hb, hσ', y', hy', rfl⟩
    · exact apply_of_empty f hf _ hσ y hz
    · exact apply_eq_apply f hf hff ha hb hσ hσ' hy'.symm

/-- Prescribed values are carried by simplicial operators. -/
theorem HornValue.map {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l l' : SimplexCategoryᵒᵖ}
    (θ : l ⟶ l') {z : ((simplexLabels s).obj K).obj l} {w : (Z.obj K).obj l}
    (h : HornValue (c := c) f z w) :
    HornValue (c := c) f (((simplexLabels s).obj K).map θ z) ((Z.obj K).map θ w) := by
  rcases h with ⟨hM, hw⟩ | ⟨a, ha, hσ, y, hy, hw⟩
  · refine Or.inl ⟨Set.eq_empty_of_forall_notMem fun v hv ↦
      Set.eq_empty_iff_forall_notMem.1 hM _ hv, ?_⟩
    exact (NatTrans.naturality_apply (c.app K) θ _).trans (congrArg ((Z.obj K).map θ) hw)
  · exact Or.inr ⟨a, ha, hσ, _,
      (NatTrans.naturality_apply ((act (faceHom a ha).op rfl).app K) θ y).trans
        (congrArg (((simplexLabels s).obj K).map θ) hy),
      (NatTrans.naturality_apply ((f (faceHom a ha) hσ).app K) θ y).trans
        (congrArg ((Z.obj K).map θ) hw)⟩

/-- Prescribed values are carried by the maps of the diagram. -/
theorem HornValue.app {K K' : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (φ : K ⟶ K') {z : ((simplexLabels s).obj K).obj l} {w : (Z.obj K).obj l}
    (h : HornValue (c := c) f z w) :
    HornValue (c := c) f (((simplexLabels s).map φ).app l z) ((Z.map φ).app l w) := by
  rcases h with ⟨hM, hw⟩ | ⟨a, ha, hσ, y, hy, hw⟩
  · refine Or.inl ⟨Set.eq_empty_of_forall_notMem fun v hv ↦
      Set.eq_empty_iff_forall_notMem.1 hM _ hv.1, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality φ) l) _).trans
      (congrArg ((Z.map φ).app l) hw)
  · have hy' := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((act (faceHom a ha).op rfl : simplexLabels ((planeSimplices r e n).map (faceHom a ha).op s) ⟶
        simplexLabels s).naturality φ) l) y
    have hw' := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((f (faceHom a ha) hσ).naturality φ) l) y
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hy] at hy'
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hw] at hw'
    exact Or.inr ⟨a, ha, hσ, _, hy', hw'⟩

variable (i) in
/-- The faces of a horn. -/
def hornFaces : Finset (Finset (Fin (m + 1))) :=
  (Finset.univ.filter fun j ↦ j ≠ i).image fun j ↦ Finset.univ.erase j

/-- The faces of a horn contain its vertex. -/
theorem mem_of_mem_hornFaces {a : Finset (Fin (m + 1))} (ha : a ∈ hornFaces i) : i ∈ a := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
  exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hj).2.symm, Finset.mem_univ i⟩

/-- The inclusion of a face of a horn avoids a vertex. -/
theorem avoids_faceHom {a : Finset (Fin (m + 1))} (haS : a ∈ hornFaces i) (ha : a.Nonempty) :
    Avoids i (faceHom a ha) := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 haS
  exact ⟨j, (Finset.mem_filter.1 hj).2, fun k ↦ (Finset.mem_erase.1
    (Finset.orderEmbOfFin_mem _ (Nat.sub_add_cancel ha.card_pos).symm k)).1⟩

/-- Every tangle over the horn has a prescribed value. -/
theorem exists_hornValue (hm : ∃ j, j ≠ i) {K : (Fin (e + n) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} {z : ((simplexLabels s).obj K).obj l}
    (hz : (Sub.union (piece s {i}) (Sub.unionFaces (piece s) (hornFaces i))).Mem z) :
    ∃ w, HornValue (c := c) f z w := by
  obtain ⟨a, haS, hz⟩ : ∃ a ∈ hornFaces i, (piece s a).Mem z := by
    rcases hz with hz | hz
    · obtain ⟨j, hj⟩ := hm
      exact ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, rfl⟩,
        piece_mono (Finset.singleton_subset_iff.2
          (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i⟩)) z hz⟩
    · exact Sub.mem_unionFaces.1 hz
  rcases hz with hz | ⟨hlab, ht⟩
  · exact ⟨_, Or.inl ⟨hz, rfl⟩⟩
  · have ha : a.Nonempty := ⟨i, mem_of_mem_hornFaces haS⟩
    obtain ⟨y, hy⟩ := exists_act_eq ha rfl z hlab ht
    exact ⟨_, Or.inr ⟨a, ha, avoids_faceHom haS ha, y, hy, rfl⟩⟩

include hf hff in
/-- The prescribed values extend to a map on the simplex. -/
theorem exists_hom_of_hornValue (hZ : IsTarget Z) (hm : ∃ j, j ≠ i) :
    ∃ g : simplexLabels s ⟶ Z, ∀ {K : (Fin (e + n) → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (z : ((simplexLabels s).obj K).obj l) (w : (Z.obj K).obj l),
      (Sub.union (piece s {i}) (Sub.unionFaces (piece s) (hornFaces i))).Mem z →
        HornValue (c := c) f z w → (g.app K).app l z = w := by
  let U := Sub.union (piece s {i}) (Sub.unionFaces (piece s) (hornFaces i))
  let g₀ : U.toDiagram ⟶ Z :=
    { app := fun K ↦
        { app := fun l ↦ ↾fun z ↦ (exists_hornValue (c := c) f hm z.2).choose
          naturality := fun l l' θ ↦ by
            ext z
            exact HornValue.unique f hf hff
              (exists_hornValue (c := c) f hm (Subtype.property _)).choose_spec
              ((exists_hornValue (c := c) f hm z.2).choose_spec.map f θ) }
      naturality := fun K K' φ ↦ by
        ext l z
        exact HornValue.unique f hf hff
          (exists_hornValue (c := c) f hm (Subtype.property _)).choose_spec
          ((exists_hornValue (c := c) f hm z.2).choose_spec.app f φ) }
  obtain ⟨g, hg⟩ := (isLocal_unionFaces_piece (s := s) i (hornFaces i)
    fun _ ↦ mem_of_mem_hornFaces).exists_extension hZ g₀
  exact ⟨g, fun {K l} z w hz hw ↦ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app hg K) l) ⟨z, hz⟩).trans
      (HornValue.unique f hf hff (exists_hornValue (c := c) f hm hz).choose_spec hw)⟩

include hf hff in
/-- **Compatible maps on the faces of a horn extend to the simplex.** -/
theorem exists_hom_of_horn (hZ : IsTarget Z) (hm : ∃ j, j ≠ i) :
    ∃ g : simplexLabels s ⟶ Z, emptyAlong r e n s ≫ g = tensorFst _ _ ≫ c ∧
      ∀ {q : SimplexCategory} (σ : q ⟶ ⦋m⦌) (hσ : Avoids i σ), act σ.op rfl ≫ g = f σ hσ := by
  obtain ⟨g, hgval⟩ := exists_hom_of_hornValue f hf hff hZ hm
  refine ⟨g, ?_, fun {q} σ hσ ↦ ?_⟩
  · refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun p ↦ ?_)
    exact hgval _ _ (Or.inl (Or.inl rfl)) (Or.inl ⟨rfl, rfl⟩)
  · refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun y ↦ ?_)
    obtain ⟨j, hji, hj⟩ := id hσ
    have haS : Finset.univ.erase j ∈ hornFaces i :=
      Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hji⟩, rfl⟩
    have ha : (Finset.univ.erase j).Nonempty := ⟨i, mem_of_mem_hornFaces haS⟩
    obtain ⟨τ, rfl⟩ := exists_comp_faceHom ha σ
      fun k ↦ Finset.mem_erase.2 ⟨hj k, Finset.mem_univ _⟩
    have hs : (planeSimplices r e n).map τ.op
        ((planeSimplices r e n).map (faceHom _ ha).op s) =
          (planeSimplices r e n).map (τ ≫ faceHom _ ha).op s := by simp
    have hy : ((act (faceHom _ ha).op rfl).app K).app l (((act τ.op hs).app K).app l y) =
        ((act (τ ≫ faceHom _ ha).op rfl).app K).app l y :=
      act_act_apply (faceHom _ ha) τ _ rfl hs y
    refine hgval _ _ (Or.inr (Sub.mem_unionFaces.2 ⟨_, haS,
      (congrArg (fun w ↦ (piece s (Finset.univ.erase j)).Mem w) hy).mp (mem_piece_act ha rfl _)⟩))
        ?_
    exact Or.inr ⟨_, ha, avoids_faceHom haS ha, _, hy, ConcreteCategory.congr_hom
      (NatTrans.congr_app
      (NatTrans.congr_app (hff (faceHom _ ha) τ _ rfl (avoids_faceHom haS ha) hσ hs) K) l) y⟩

end Horn

variable (r c) in
/-- **The theories over the simplices of planes are a Kan fibration**, for a target. -/
theorem fibration_proj (hZ : IsTarget Z) : Fibration (proj r c) := by
  rw [fibration_iff]
  intro _ _ j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let s := SSet.yonedaEquiv v
  let vert {q : SimplexCategory} (σ : q ⟶ ⦋m + 1⦌) : (Δ[m + 1] : SSet.{0}).obj (op q) :=
    SSet.stdSimplex.objEquiv.symm σ
  have hmem : ∀ {q : SimplexCategory} (σ : q ⟶ ⦋m + 1⦌), Avoids i σ →
      vert σ ∈ (SSet.horn (m + 1) i).obj _ := fun {q} σ ⟨j, hji, hj⟩ h ↦ by
    rcases (Set.eq_univ_iff_forall.1 h j) with ⟨k, hk⟩ | hk
    · exact hj k hk
    · exact hji (Set.mem_singleton_iff.1 hk)
  let val {q : SimplexCategory} (σ : q ⟶ ⦋m + 1⦌) (hσ : Avoids i σ) : Simplex (r := r) c (op q) :=
    u.app (op q) ⟨vert σ, hmem σ hσ⟩
  have hbase : ∀ {q : SimplexCategory} (σ : q ⟶ ⦋m + 1⦌) (hσ : Avoids i σ),
      (val σ hσ).base = (planeSimplices r e n).map σ.op s := fun {q} σ hσ ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op q))
      (⟨vert σ, hmem σ hσ⟩ : (SSet.horn (m + 1) i : SSet.{0}).obj (op q))).trans ?_
    have hv : v = SSet.yonedaEquiv.symm s := (Equiv.symm_apply_apply _ v).symm
    rw [hv]
    rfl
  obtain ⟨g, hg₀, hg⟩ := exists_hom_of_horn
    (fun σ hσ ↦ (val σ hσ).mapAt (hbase σ hσ))
    (fun σ hσ ↦ Simplex.emptyAlong_mapAt _ _)
    (fun {p q} σ τ ρ hρ' hσ hρ hs ↦ by
      subst hρ'
      exact Simplex.mapAt_pull τ.op (val σ hσ) ((congrArg (u.app (op p)) (Subtype.ext rfl :
        (⟨vert (τ ≫ σ), hmem _ hρ⟩ : (SSet.horn (m + 1) i : SSet.{0}).obj (op p)) =
          (SSet.horn (m + 1) i : SSet.{0}).map τ.op ⟨vert σ, hmem σ hσ⟩)).trans
            (NatTrans.naturality_apply u τ.op _)) _ _ _)
    hZ (exists_ne i)
  let x : Simplex (r := r) c (op ⦋m + 1⦌) := ⟨s, g, hg₀⟩
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm x, ?_, ?_⟩
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨z, hz⟩ := z
    obtain ⟨σ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
    have hσ : Avoids i σ := by
      obtain ⟨j, hj⟩ := not_forall.1 fun h ↦ hz (Set.eq_univ_of_forall h)
      exact ⟨j, fun h ↦ hj (Or.inr h), fun k hk ↦ hj (Or.inl ⟨k, hk⟩)⟩
    refine Simplex.ext' (hbase σ hσ).symm fun h ↦ ?_
    exact (hg σ hσ).symm
  · refine SSet.yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact congrArg ((proj r c).app (op ⦋m + 1⦌)) (Equiv.apply_symm_apply SSet.yonedaEquiv x)

end TangleGeneral.Descent
