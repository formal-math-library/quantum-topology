import Canon.TangleGeneral.Glued.Proofs.SingularOver
import Canon.TangleGeneral.Local.Proofs.Singular

/-!
# The maps out of a family of diagrams form a fibration

When the faces of the members of a family are local monomorphisms and meet over a part only as
those of a simplex do, the maps out of the members are a Kan fibration over the simplices of the
base and the maps out of the part.

## Main definitions

* `TangleGeneral.Glued.MeetsOver α`: the faces of the members meet over the part.

## Main results

* `TangleGeneral.Glued.MeetsOver.fibration`: the Kan fibration.
* `TangleGeneral.Glued.fibration_fibreLabel`: its fibres over a map on the part are fibred over
  the base.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplexCategory
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open TangleGeneral.Local (Diagram sing Sub IsLocal IsTarget injective_app_of_mono)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T : SSet.{0}} {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N} {Z : Diagram N}
  {G : SimplexCategory ⥤ Diagram N}

/-- A face of a simplex, as a map of elements. -/
abbrev face {n : ℕ} (s : T _⦋n + 1⦌) (i : Fin (n + 2)) : element (T.δ i s) ⟶ element s :=
  elementMap (δ i).op rfl

/-- The faces of the members are local monomorphisms, which meet over the part only as those of
a simplex do. -/
structure MeetsOver (α : elementDegree T ⋙ G ⟶ P) : Prop where
  /-- The part is included by monomorphisms. -/
  mono : ∀ e, Mono (α.app e)
  /-- The faces are monomorphisms. -/
  mono_δ : ∀ n (s : T _⦋n + 1⦌) (i : Fin (n + 2)), Mono (P.map (face s i))
  /-- A point whose face is in the part is in the part. -/
  mem_range : ∀ n (s : T _⦋n + 1⦌) (i : Fin (n + 2)) {K : (Fin N → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (y : ((P.obj (element (T.δ i s))).obj K).obj l),
    (Sub.range (α.app (element s))).Mem (((P.map (face s i)).app K).app l y) →
      (Sub.range (α.app (element (T.δ i s)))).Mem y
  /-- Two faces meet in the common face of theirs. -/
  exists_face : ∀ n (i j : Fin (n + 2)), i ≤ j → ∀ (s : T _⦋n + 2⦌) (s' : T _⦋n⦌)
    (h₁ : T.map (δ j).op (T.δ i.castSucc s) = s') (h₂ : T.map (δ i).op (T.δ j.succ s) = s')
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : ((P.obj (element (T.δ i.castSucc s))).obj K).obj l)
    (y' : ((P.obj (element (T.δ j.succ s))).obj K).obj l),
    ((P.map (face s i.castSucc)).app K).app l y = ((P.map (face s j.succ)).app K).app l y' →
      ∃ z, ((P.map (elementMap (δ j).op h₁)).app K).app l z = y ∧
        ((P.map (elementMap (δ i).op h₂)).app K).app l z = y'
  /-- The faces are local. -/
  local_δ : ∀ n (s : T _⦋n + 1⦌) (i : Fin (n + 2)), IsLocal (P.map (face s i))
  /-- So are those of the part. -/
  local_part : ∀ n (i : Fin (n + 2)), IsLocal (G.map (δ i))

/-- Reading depends on the operator alone. -/
theorem OverSimplex.read_eq {L M : SimplexCategoryᵒᵖ} (x : OverSimplex P Z L) {θ θ' : L ⟶ M}
    (e : θ = θ') {s : T.obj M} (h : T.map θ x.base = s) (h' : T.map θ' x.base = s) :
    x.read θ h = x.read θ' h' := by
  subst e
  rfl

/-- Equal images give equal readings. -/
theorem OverSimplex.read_congr {L L' M : SimplexCategoryᵒᵖ} {x : OverSimplex P Z L}
    {y : OverSimplex P Z L'} (θ : L ⟶ M) (η : L' ⟶ M)
    (e : (singOver P Z).map θ x = (singOver P Z).map η y) {s : T.obj M}
    (h : T.map θ x.base = s) (h' : T.map η y.base = s) : x.read θ h = y.read η h' := by
  have key : ∀ {z z' : OverSimplex P Z M}, z = z' → ∀ (hz : T.map (𝟙 M) z.base = s)
      (hz' : T.map (𝟙 M) z'.base = s), z.read (𝟙 M) hz = z'.read (𝟙 M) hz' := by
    rintro z _ rfl _ _
    rfl
  subst h
  refine ((?_ : _ = ((singOver P Z).map θ x).read (𝟙 M) (T.map_id_apply M _)).trans
    (key e (T.map_id_apply M _) ((T.map_id_apply M _).trans h'))).trans ?_
  · exact (OverSimplex.read_id (⟨_, x.read θ rfl⟩ : OverSimplex P Z M) (T.map_id_apply M _)).symm
  · exact (y.map_read η (𝟙 M) (s := T.map η y.base) rfl _
      (show T.map (η ≫ 𝟙 M) y.base = T.map θ x.base by simpa using h')).trans
        (y.read_eq (Category.comp_id η) _ h')

/-- Faces of two faces of a horn which agree in the simplex have equal images. -/
theorem map_app_horn_face {X : SSet.{0}} {n : ℕ} {k : Fin (n + 3)}
    (u : (Λ[n + 2, k] : SSet.{0}) ⟶ X) {a b : Fin (n + 2)} {i j : Fin (n + 3)} (hi : i ≠ k)
    (hj : j ≠ k) (e : δ a ≫ δ i = δ b ≫ δ j) :
    X.map (δ a).op (u.app (op ⦋n + 1⦌) (SSet.horn.face k i hi)) =
      X.map (δ b).op (u.app (op ⦋n + 1⦌) (SSet.horn.face k j hj)) := by
  refine (NatTrans.naturality_apply u (δ a).op _).symm.trans ((congrArg (u.app _) ?_).trans
    (NatTrans.naturality_apply u (δ b).op _))
  refine Subtype.ext ?_
  change (Δ[n + 2] : SSet.{0}).map (δ a).op (SSet.stdSimplex.objEquiv.symm (δ i)) =
    (Δ[n + 2] : SSet.{0}).map (δ b).op (SSet.stdSimplex.objEquiv.symm (δ j))
  rw [SSet.stdSimplex.map_objEquiv_symm, SSet.stdSimplex.map_objEquiv_symm]
  exact congrArg _ e

variable {α : elementDegree T ⋙ G ⟶ P}

/-- The part of a face goes to the part. -/
theorem face_app_part {n : ℕ} (s : T _⦋n + 1⦌) (i : Fin (n + 2))
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (x : ((G.obj ⦋n⦌).obj K).obj l) :
    ((P.map (face s i)).app K).app l (((α.app (element (T.δ i s))).app K).app l x) =
      ((α.app (element s)).app K).app l (((G.map (δ i)).app K).app l x) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (α.naturality (face s i)) K) l) x).symm

/-- Maps on the images of some maps which agree where these meet give a map on their union. -/
theorem exists_desc_images {ι : Type} {F : Diagram N} {Q : ι → Diagram N} (f : ∀ i, Q i ⟶ F)
    (W : Sub F) (hf : ∀ i {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y : ((Q i).obj K).obj l), W.Mem (((f i).app K).app l y))
    (hW : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj K).obj l),
      W.Mem z → ∃ i y, ((f i).app K).app l y = z)
    (w : ∀ i, Q i ⟶ Z)
    (hw : ∀ i j {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y : ((Q i).obj K).obj l) (y' : ((Q j).obj K).obj l),
      ((f i).app K).app l y = ((f j).app K).app l y' →
        ((w i).app K).app l y = ((w j).app K).app l y') :
    ∃ L : W.toDiagram ⟶ Z, ∀ i, Sub.lift (f i) W (hf i) ≫ L = w i := by
  choose ι' v hv using @hW
  let val {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (W.toDiagram.obj K).obj l) : (Z.obj K).obj l :=
    ((w (ι' z.1 z.2)).app K).app l (v z.1 z.2)
  have hval : ∀ i {K l} (y : ((Q i).obj K).obj l) (z : (W.toDiagram.obj K).obj l),
      ((f i).app K).app l y = z.1 → val z = ((w i).app K).app l y := fun i K l y z e ↦
    hw _ _ _ _ ((hv z.1 z.2).trans e.symm)
  refine ⟨{ app := fun K ↦ { app := fun l ↦ ↾val, naturality := fun l l' a ↦ ?_ }
            naturality := fun K K' a ↦ ?_ }, fun i ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine (hval _ (((Q _).obj K).map a (v z.1 z.2)) _ ?_).trans
      (NatTrans.naturality_apply ((w _).app K) a _)
    exact (NatTrans.naturality_apply ((f _).app K) a _).trans
      (congrArg ((F.obj K).map a) (hv z.1 z.2))
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine (hval _ (((Q _).map a).app l (v z.1 z.2)) _ ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((w _).naturality a) l) _)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((f _).naturality a) l) _).trans
      (congrArg ((F.map a).app l) (hv z.1 z.2))
  · refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun y ↦ ?_)
    exact hval i y _ rfl

namespace MeetsOver

/-- The part and some faces of the member of a simplex. -/
def faces (α : elementDegree T ⋙ G ⟶ P) {n : ℕ} (s : T _⦋n + 1⦌) (S : Finset (Fin (n + 2))) :
    Sub (P.obj (element s)) :=
  Sub.union (Sub.range (α.app (element s))) (Sub.iUnion fun i : S ↦ Sub.range (P.map (face s i.1)))

/-- Two different faces meet in a common face. -/
theorem exists_common_face (h : MeetsOver α) {n : ℕ} (s : T _⦋n + 2⦌) {i j : Fin (n + 3)}
    (hij : i ≠ j) {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {y : ((P.obj (element (T.δ i s))).obj K).obj l}
    {y' : ((P.obj (element (T.δ j s))).obj K).obj l}
    (e : ((P.map (face s i)).app K).app l y = ((P.map (face s j)).app K).app l y') :
    ∃ (a b : Fin (n + 2)) (s' : T _⦋n⦌) (h₁ : T.map (δ a).op (T.δ i s) = s')
      (h₂ : T.map (δ b).op (T.δ j s) = s'),
      i.succAbove a = j ∧ δ a ≫ δ i = δ b ≫ δ j ∧
      ∃ z, ((P.map (elementMap (δ a).op h₁)).app K).app l z = y ∧
        ((P.map (elementMap (δ b).op h₂)).app K).app l z = y' := by
  have hmap : ∀ {a b : Fin (n + 2)} {i j : Fin (n + 3)}, δ a ≫ δ i = δ b ≫ δ j →
      T.map (δ a).op (T.δ i s) = T.map (δ b).op (T.δ j s) := fun e ↦
    (T.map_comp_apply _ _ s).symm.trans ((congrArg (fun f ↦ T.map f s)
      (congrArg Quiver.Hom.op e :)).trans (T.map_comp_apply _ _ s))
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨a, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hlt)
    have hle : b ≤ a := Fin.castSucc_lt_succ_iff.1 hlt
    obtain ⟨z, hz, hz'⟩ := h.exists_face n b a hle s _ rfl (hmap (δ_comp_δ hle)) y y' e
    exact ⟨a, b, _, rfl, hmap (δ_comp_δ hle), Fin.succAbove_castSucc_of_le _ _ hle,
      (δ_comp_δ hle).symm, z, hz, hz'⟩
  · obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hlt)
    have hle : a ≤ b := Fin.castSucc_lt_succ_iff.1 hlt
    obtain ⟨z, hz', hz⟩ := h.exists_face n a b hle s _ (hmap (δ_comp_δ hle).symm) rfl y' y e.symm
    exact ⟨a, b, _, rfl, hmap (δ_comp_δ hle).symm, Fin.succAbove_succ_of_le _ _ hle,
      δ_comp_δ hle, z, hz, hz'⟩

/-- Maps read on two faces from simplices with the same faces agree where the two faces meet. -/
theorem read_app_eq_of_meet (h : MeetsOver α) {n : ℕ} (s : T _⦋n + 2⦌) {i j : Fin (n + 3)}
    {x x' : OverSimplex P Z (op ⦋n + 1⦌)} (hx : T.map (𝟙 (op ⦋n + 1⦌)) x.base = T.δ i s)
    (hx' : T.map (𝟙 (op ⦋n + 1⦌)) x'.base = T.δ j s)
    (hu : ∀ a b, δ a ≫ δ i = δ b ≫ δ j →
      (singOver P Z).map (δ a).op x = (singOver P Z).map (δ b).op x')
    (hij : i ≠ j) {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {y : ((P.obj (element (T.δ i s))).obj K).obj l}
    {y' : ((P.obj (element (T.δ j s))).obj K).obj l}
    (e : ((P.map (face s i)).app K).app l y = ((P.map (face s j)).app K).app l y') :
    ((x.read (𝟙 _) hx).app K).app l y = ((x'.read (𝟙 _) hx').app K).app l y' := by
  obtain ⟨a, b, s', h₁, h₂, -, hab, z, rfl, rfl⟩ := h.exists_common_face s hij e
  have hw : P.map (elementMap (δ a).op h₁) ≫ x.read (𝟙 _) hx =
      P.map (elementMap (δ b).op h₂) ≫ x'.read (𝟙 _) hx' := by
    have h₁' : T.map (δ a).op x.base = s' :=
      (congrArg (T.map (δ a).op) ((T.map_id_apply _ _).symm.trans hx)).trans h₁
    have h₂' : T.map (δ b).op x'.base = s' :=
      (congrArg (T.map (δ b).op) ((T.map_id_apply _ _).symm.trans hx')).trans h₂
    refine (x.map_read _ _ hx h₁ (by simpa using h₁')).trans
      (Eq.trans ?_ (x'.map_read _ _ hx' h₂ (by simpa using h₂')).symm)
    simp only [Category.id_comp]
    exact OverSimplex.read_congr _ _ (hu a b hab) h₁' h₂'
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hw K) l) z

/-- **The part and some but not all faces** are included by a local map. -/
theorem isLocal_ι_faces (h : MeetsOver α) :
    ∀ (n : ℕ) (s : T _⦋n + 1⦌) (S : Finset (Fin (n + 2))), S.Nonempty → S ≠ Finset.univ →
      IsLocal (faces α s S).ι := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro s S hS hne
  have := h.mono
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    have := h.mono_δ n s i
    have hVW : Sub.range (P.map (face s i)) ≤ faces α s {i} := fun _ _ _ hz ↦
      Or.inr ⟨⟨i, Finset.mem_singleton_self i⟩, hz⟩
    refine IsLocal.of_comp_left ?_ (show IsLocal (Sub.homOfLE hVW ≫ _) from
      (Sub.homOfLE_ι hVW).symm ▸ Sub.isLocal_ι_range _ (h.local_δ n s i))
    refine Sub.isLocal_of_attach (α.app (element s)) hVW (fun x ↦ Or.inl ⟨x, rfl⟩) (fun z hz ↦ ?_)
      (fun x x' _ _ e ↦ injective_app_of_mono _ _ _ e) ?_
    · rcases hz with hz | ⟨⟨j, hj⟩, hz⟩
      · exact Or.inr hz
      · obtain rfl := Finset.mem_singleton.1 hj
        exact Or.inl hz
    · have : Mono (G.map (δ i)) := by
        exact @mono_of_mono_fac _ _ _ _ _ _ _ _
          (@mono_comp _ _ _ _ _ _ (h.mono _) _ (h.mono_δ n s i))
          (show G.map (δ i) ≫ α.app (element s) = α.app (element (T.δ i s)) ≫ P.map (face s i)
            from α.naturality (face s i))
      rw [show Sub.preimage (α.app (element s)) (Sub.range (P.map (face s i))) =
        Sub.range (G.map (δ i)) from Sub.ext fun {K l} x ↦ ⟨?_, ?_⟩]
      · exact @Sub.isLocal_ι_range _ _ _ _ this (h.local_part n i)
      · rintro ⟨y, hy⟩
        obtain ⟨x', rfl⟩ := h.mem_range n s i y ⟨x, hy.symm⟩
        exact ⟨x', injective_app_of_mono (α.app (element s)) K l
          ((face_app_part s i x').symm.trans hy)⟩
      · rintro ⟨x', rfl⟩
        exact ⟨_, face_app_part s i x'⟩
  | cons i S hi hS ih =>
    have := h.mono_δ n s i
    have hle : faces α s S ≤ faces α s (Finset.cons i S hi) := fun _ _ _ hz ↦
      hz.imp id fun ⟨j, hj⟩ ↦ ⟨⟨j.1, Finset.mem_cons_of_mem j.2⟩, hj⟩
    refine IsLocal.of_comp_left ?_ (show IsLocal (Sub.homOfLE hle ≫ _) from
      (Sub.homOfLE_ι hle).symm ▸ ih fun e ↦ hi (e ▸ Finset.mem_univ i))
    refine Sub.isLocal_of_attach (P.map (face s i)) hle
      (fun y ↦ Or.inr ⟨⟨i, Finset.mem_cons_self i S⟩, y, rfl⟩) (fun z hz ↦ ?_)
      (fun y y' _ _ e ↦ injective_app_of_mono _ _ _ e) ?_
    · rcases hz with hz | ⟨⟨j, hj⟩, hz⟩
      · exact Or.inl (Or.inl hz)
      · rcases Finset.mem_cons.1 hj with rfl | hj
        · exact Or.inr hz
        · exact Or.inl (Or.inr ⟨⟨j, hj⟩, hz⟩)
    obtain ⟨j, hj⟩ := hS
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Finset.cons i S hi := by
      by_contra hc
      push Not at hc
      exact hne (Finset.eq_univ_of_forall hc)
    have hji : j ≠ i := fun e ↦ hi (e ▸ hj)
    have hli : l₀ ≠ i := fun e ↦ hl₀ (e ▸ Finset.mem_cons_self i S)
    obtain _ | m := n
    · have : j = l₀ := by omega
      exact absurd (Finset.mem_cons_of_mem hj) (this ▸ hl₀)
    rw [show Sub.preimage (P.map (face s i)) (faces α s S) =
      faces α (T.δ i s) (Finset.univ.filter fun a ↦ i.succAbove a ∈ S) from
      Sub.ext fun {K l} y ↦ ⟨?_, ?_⟩]
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hji
      obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hli
      refine IH m (Nat.lt_succ_self m) _ _ ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha ▸ hj⟩⟩
        fun e ↦ hl₀ (Finset.mem_cons_of_mem ?_)
      have hc' : c ∈ Finset.univ.filter fun a ↦ i.succAbove a ∈ S := e.symm ▸ Finset.mem_univ c
      exact hc ▸ (Finset.mem_filter.1 hc').2
    · rintro (hy | ⟨⟨j', hj'⟩, y', hy⟩)
      · exact Or.inl (h.mem_range (m + 1) s i y hy)
      · obtain ⟨a, b, s', h₁, h₂, hab, -, z, hz, -⟩ :=
          h.exists_common_face s (i := i) (j := j') (by rintro rfl; exact hi hj') hy.symm
        subst h₁
        exact Or.inr ⟨⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab ▸ hj'⟩⟩, z, hz⟩
    · rintro (⟨x, rfl⟩ | ⟨⟨a, ha⟩, z, rfl⟩)
      · exact Or.inl ⟨_, (face_app_part s i x).symm⟩
      · obtain ⟨θ, hθ⟩ := eq_comp_δ_of_not_surjective' (δ a ≫ δ i) (i.succAbove a)
          fun x ↦ (Fin.succAbove_right_injective.ne (Fin.succAbove_ne a x) :
            i.succAbove (a.succAbove x) ≠ i.succAbove a)
        have hs : T.map θ.op (T.δ (i.succAbove a) s) = T.δ a (T.δ i s) :=
          (T.map_comp_apply _ _ s).symm.trans ((congrArg (fun f ↦ T.map f s)
            (congrArg Quiver.Hom.op hθ.symm :)).trans (T.map_comp_apply _ _ s))
        refine Or.inr ⟨⟨i.succAbove a, (Finset.mem_filter.1 ha).2⟩,
          ((P.map (elementMap θ.op hs)).app K).app l z, ?_⟩
        have e : P.map (elementMap θ.op hs) ≫ P.map (face s (i.succAbove a)) =
            P.map (face (T.δ i s) a) ≫ P.map (face s i) := by
          rw [← P.map_comp, ← P.map_comp]
          exact congrArg P.map (Quiver.Hom.unop_inj (CategoryOfElements.ext _ _ _
            (congrArg Quiver.Hom.op hθ.symm :)))
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e K) l) z

/-- **The maps out of the members form a Kan fibration** over the simplices of the base and the
maps out of the part. -/
theorem fibration (h : MeetsOver α) (hZ : IsTarget Z) :
    Fibration (lift (singOverLabel P Z) (singOverValue Z α)) := by
  rw [fibration_iff]
  intro _ _ j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {u w} sq ↦ ?_⟩
  let s : T _⦋n + 1⦌ := (SSet.yonedaEquiv w).1
  let g : G.obj ⦋n + 1⦌ ⟶ Z := (SSet.yonedaEquiv w).2
  let x (j : Fin (n + 2)) (hj : j ≠ k) : OverSimplex P Z (op ⦋n⦌) :=
    u.app (op ⦋n⦌) (SSet.horn.face k j hj)
  have hx : ∀ j hj, (lift (singOverLabel P Z) (singOverValue Z α)).app (op ⦋n⦌) (x j hj) =
      (T.δ j s, G.map (δ j) ≫ g) := fun j hj ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋n⦌))
      (SSet.horn.face k j hj)).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply w (δ j).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)))
    refine congrArg (w.app (op ⦋n⦌)) ?_
    rw [SSet.stdSimplex.map_objEquiv_symm]
    exact SSet.stdSimplex.objEquiv.injective (by simp [SSet.horn.face]; rfl)
  have hb : ∀ j hj, T.map (𝟙 (op ⦋n⦌)) (x j hj).base = T.δ j s := fun j hj ↦
    (T.map_id_apply _ _).trans (congrArg Prod.fst (hx j hj) :)
  let φ (j : {j // j ∈ Finset.univ.erase k}) : P.obj (element (T.δ j.1 s)) ⟶ Z :=
    (x j.1 (Finset.ne_of_mem_erase j.2)).read (𝟙 _) (hb _ _)
  let Q : Option {j // j ∈ Finset.univ.erase k} → Diagram N :=
    fun o ↦ o.elim (G.obj ⦋n + 1⦌) fun j ↦ P.obj (element (T.δ j.1 s))
  let f : ∀ o, Q o ⟶ P.obj (element s) := fun o ↦ match o with
    | none => α.app (element s)
    | some j => P.map (face s j.1)
  let v : ∀ o, Q o ⟶ Z := fun o ↦ match o with
    | none => g
    | some j => φ j
  have hpart : ∀ (j : {j // j ∈ Finset.univ.erase k}),
      α.app (element (T.δ j.1 s)) ≫ φ j = G.map (δ j.1) ≫ g := fun j ↦ by
    refine Eq.trans ?_ (congrArg Prod.snd (hx j.1 (Finset.ne_of_mem_erase j.2)) :)
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (x j.1 (Finset.ne_of_mem_erase j.2)).map)
      (α.naturality (elementMap (𝟙 (op ⦋n⦌)) (hb j.1 (Finset.ne_of_mem_erase j.2)))).symm).trans ?_)
    exact congrArg (· ≫ (x j.1 (Finset.ne_of_mem_erase j.2)).map)
      ((congrArg (· ≫ α.app _) (G.map_id ⦋n⦌)).trans (Category.id_comp _))
  have := h.mono
  have hmixed : ∀ (j : {j // j ∈ Finset.univ.erase k}) {K : (Fin N → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (x₀ : ((G.obj ⦋n + 1⦌).obj K).obj l)
      (y : ((P.obj (element (T.δ j.1 s))).obj K).obj l),
      ((α.app (element s)).app K).app l x₀ = ((P.map (face s j.1)).app K).app l y →
        (g.app K).app l x₀ = ((φ j).app K).app l y := by
    intro j K l x₀ y e
    obtain ⟨x', rfl⟩ := h.mem_range n s j.1 y ⟨x₀, e⟩
    obtain rfl : x₀ = ((G.map (δ j.1)).app K).app l x' :=
      injective_app_of_mono (α.app (element s)) K l (e.trans (face_app_part s j.1 x'))
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (hpart j) K) l) x').symm
  have hface : ∀ (i j : {j // j ∈ Finset.univ.erase k}) {K : (Fin N → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (y : ((P.obj (element (T.δ i.1 s))).obj K).obj l)
      (y' : ((P.obj (element (T.δ j.1 s))).obj K).obj l),
      ((P.map (face s i.1)).app K).app l y = ((P.map (face s j.1)).app K).app l y' →
        ((φ i).app K).app l y = ((φ j).app K).app l y' := by
    intro i j K l y y' e
    by_cases hij : i = j
    · subst hij
      have := h.mono_δ n s i.1
      rw [injective_app_of_mono _ K l e]
    have hi := Finset.ne_of_mem_erase i.2
    have hj := Finset.ne_of_mem_erase j.2
    have hij' : i.1 ≠ j.1 := fun e ↦ hij (Subtype.ext e)
    obtain _ | m := n
    · exact absurd hij' (by omega)
    exact h.read_app_eq_of_meet s (hb _ hi) (hb _ hj) (fun a b ↦ map_app_horn_face u hi hj) hij' e
  obtain ⟨L, hL⟩ := exists_desc_images f (faces α s (Finset.univ.erase k))
    (fun o {K l} y ↦ match o with
      | none => Or.inl ⟨y, rfl⟩
      | some j => Or.inr ⟨j, y, rfl⟩)
    (fun z hz ↦ hz.elim (fun ⟨y, hy⟩ ↦ ⟨none, y, hy⟩) fun ⟨j, y, hy⟩ ↦ ⟨some j, y, hy⟩)
    v (fun o o' {K l} y y' e ↦ match o, o' with
      | none, none => congrArg ((g.app K).app l)
        (@injective_app_of_mono _ _ _ _ (h.mono _) K l _ _ e)
      | none, some j => hmixed j y y' e
      | some i, none => (hmixed i y' y e.symm).symm
      | some i, some j => hface i j y y' e)
  obtain ⟨ψ, hψ⟩ := (h.isLocal_ι_faces n s (Finset.univ.erase k)
    ⟨k.succAbove 0, Finset.mem_erase.2 ⟨Fin.succAbove_ne k 0, Finset.mem_univ _⟩⟩
    fun e ↦ Finset.notMem_erase k _ (e ▸ Finset.mem_univ k)).exists_extension hZ L
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm ⟨s, ψ⟩, ?_, ?_⟩
  · refine SSet.horn.hom_ext _ _ fun j hj ↦ ?_
    symm
    refine OverSimplex.ext' ((T.map_id_apply _ _).symm.trans (hb j hj)) ?_
    refine ((hL (some ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩)).symm).trans ?_
    rw [← hψ]
    rfl
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg ((lift (singOverLabel P Z) (singOverValue Z α)).app (op ⦋n + 1⦌))
      (Equiv.apply_symm_apply SSet.yonedaEquiv (⟨s, ψ⟩ : OverSimplex P Z (op ⦋n + 1⦌)))).trans ?_
    refine Prod.ext rfl ?_
    change α.app (element s) ≫ ψ = g
    refine Eq.trans ?_ (hL none)
    rw [← hψ]
    rfl

end MeetsOver

/-- The fibre over a point of a fibration over the product is fibred over the other factor. -/
theorem fibration_fibreLabel {Y B : SSet.{0}} {ρ : Y ⟶ T} {β : Y ⟶ B} [Fibration (lift ρ β)]
    (c : (Δ[0] : SSet.{0}) ⟶ B) : Fibration (Limits.pullback.fst β c ≫ ρ) := by
  rw [fibration_iff]
  intro A D j hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  have : HasLiftingProperty j (lift ρ β) := (fibration_iff _).1 inferInstance j hj
  let t : D ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from D
  have sq' : CommSq (u ≫ Limits.pullback.fst β c) j (lift ρ β) (lift v (t ≫ c)) :=
    ⟨CartesianMonoidalCategory.hom_ext _ _ (by simpa using sq.w) (by
      simp only [Category.assoc, lift_snd, Limits.pullback.condition]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ c) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
  have h₁ := sq'.fac_right =≫ fst _ _
  have h₂ := sq'.fac_right =≫ snd _ _
  rw [Category.assoc, lift_fst, lift_fst] at h₁
  rw [Category.assoc, lift_snd, lift_snd] at h₂
  refine CommSq.HasLift.mk' ⟨Limits.pullback.lift sq'.lift t h₂, Limits.pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, Limits.pullback.lift_fst, sq'.fac_left]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact (Limits.pullback.lift_fst_assoc _ _ _ _).trans h₁

end TangleGeneral.Glued
