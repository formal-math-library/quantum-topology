import Canon.TangleGeneral.Glued.Proofs.SingularOverRestriction

/-!
# Restriction to smaller members over a smaller part is a trivial fibration

Let smaller members include locally in larger ones, over a local inclusion of parts, and meet the
part and the faces only in their own.  If also the two ends of an edge meet only in the part, the
union of both inclusions and any faces is local in the member, so the maps out of the larger members
are a trivial fibration over the pairs of maps out of the smaller ones and of the part which agree
on the smaller part.

## Main definitions

* `TangleGeneral.Glued.RelativeOver α₂ α γ φ`: the hypotheses on members and parts.
* `TangleGeneral.Glued.RelativeOver.restriction`: restriction to the smaller members and the part.

## Main results

* `TangleGeneral.Glued.RelativeOver.isLocal_ι_faces`: the union is local in the member.
* `TangleGeneral.Glued.RelativeOver.rlp_restriction`: restriction is a trivial fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplexCategory
  Limits
open TangleGeneral.Local (Diagram sing singMap Sub IsLocal IsTarget injective_app_of_mono)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T : SSet.{0}} {G G₂ : SimplexCategory ⥤ Diagram N}
  {P₂ P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N}

/-- The smaller members and part include locally and meet the part and the faces only in
their own; the ends of an edge meet only in the part. -/
structure RelativeOver (α₂ : elementDegree T ⋙ G₂ ⟶ P₂) (α : elementDegree T ⋙ G ⟶ P)
    (γ : G₂ ⟶ G) (φ : P₂ ⟶ P) : Prop where
  /-- The smaller part goes to the part. -/
  comp : ∀ e, α₂.app e ≫ φ.app e = γ.app ((elementDegree T).obj e) ≫ α.app e
  /-- The smaller members are included by monomorphisms. -/
  mono : ∀ e, Mono (φ.app e)
  /-- So is the smaller part. -/
  mono_part : ∀ m, Mono (γ.app m)
  /-- The inclusions of the smaller members are local. -/
  isLocal : ∀ e, IsLocal (φ.app e)
  /-- So are those of the smaller part. -/
  isLocal_part : ∀ m, IsLocal (γ.app m)
  /-- A smaller point in the part is in the smaller part. -/
  mem_range : ∀ n (s : T _⦋n⦌) {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : ((P₂.obj (element s)).obj K).obj l),
    (Sub.range (α.app (element s))).Mem (((φ.app (element s)).app K).app l y) →
      (Sub.range (α₂.app (element s))).Mem y
  /-- A smaller point in a face is in the smaller face or part. -/
  mem_face : ∀ n (s : T _⦋n + 1⦌) (i : Fin (n + 2)) {K : (Fin N → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (y : ((P₂.obj (element s)).obj K).obj l),
    (Sub.range (P.map (face s i))).Mem (((φ.app (element s)).app K).app l y) →
      (Sub.union (Sub.range (α₂.app (element s))) (Sub.range (P₂.map (face s i)))).Mem y
  /-- The two ends of an edge meet only in the part. -/
  mem_end : ∀ (s : T _⦋1⦌) {i j : Fin 2}, i ≠ j → ∀ {K : (Fin N → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (y : ((P.obj (element (T.δ i s))).obj K).obj l)
    (y' : ((P.obj (element (T.δ j s))).obj K).obj l),
    ((P.map (face s i)).app K).app l y = ((P.map (face s j)).app K).app l y' →
      (Sub.range (α.app (element (T.δ i s)))).Mem y

namespace RelativeOver

variable {α₂ : elementDegree T ⋙ G₂ ⟶ P₂} {α : elementDegree T ⋙ G ⟶ P} {γ : G₂ ⟶ G}
  {φ : P₂ ⟶ P}

/-- The part and the smaller member. -/
def parts (α : elementDegree T ⋙ G ⟶ P) (φ : P₂ ⟶ P) {n : ℕ} (s : T _⦋n⦌) :
    Sub (P.obj (element s)) :=
  Sub.union (Sub.range (φ.app (element s))) (Sub.range (α.app (element s)))

/-- The part, the smaller member and some faces. -/
def faces (α : elementDegree T ⋙ G ⟶ P) (φ : P₂ ⟶ P) {n : ℕ} (s : T _⦋n + 1⦌)
    (S : Finset (Fin (n + 2))) : Sub (P.obj (element s)) :=
  Sub.union (parts α φ s) (Sub.iUnion fun i : S ↦ Sub.range (P.map (face s i.1)))

/-- The smaller part at a point of the part. -/
theorem app_comp (h : RelativeOver α₂ α γ φ) {n : ℕ} (s : T _⦋n⦌)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (b : ((G₂.obj ⦋n⦌).obj K).obj l) :
    ((φ.app (element s)).app K).app l (((α₂.app (element s)).app K).app l b) =
      ((α.app (element s)).app K).app l (((γ.app ⦋n⦌).app K).app l b) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h.comp (element s)) K) l) b

/-- The smaller member of a face goes to the face. -/
theorem face_app_member {n : ℕ} (s : T _⦋n + 1⦌) (i : Fin (n + 2))
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((P₂.obj (element (T.δ i s))).obj K).obj l) :
    ((φ.app (element s)).app K).app l (((P₂.map (face s i)).app K).app l z) =
      ((P.map (face s i)).app K).app l (((φ.app (element (T.δ i s))).app K).app l z) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (φ.naturality (face s i)) K) l) z

/-- **The part and the smaller member** are included by a local map. -/
theorem isLocal_ι_parts (h : RelativeOver α₂ α γ φ) (h' : MeetsOver α) {n : ℕ} (s : T _⦋n⦌) :
    IsLocal (parts α φ s).ι := by
  have := h.mono (element s)
  have := h'.mono (element s)
  have hle : Sub.range (φ.app (element s)) ≤ parts α φ s := fun _ _ _ hz ↦ Or.inl hz
  refine IsLocal.of_comp_left ?_ (show IsLocal (Sub.homOfLE hle ≫ _) from
    (Sub.homOfLE_ι hle).symm ▸ Sub.isLocal_ι_range _ (h.isLocal _))
  refine Sub.isLocal_of_attach (α.app (element s)) hle (fun x ↦ Or.inr ⟨x, rfl⟩) (fun z hz ↦ hz)
    (fun x x' _ _ e ↦ injective_app_of_mono _ _ _ e) ?_
  rw [show Sub.preimage (α.app (element s)) (Sub.range (φ.app (element s))) =
    Sub.range (γ.app ⦋n⦌) from Sub.ext fun {K l} x ↦ ⟨?_, ?_⟩]
  · exact @Sub.isLocal_ι_range _ _ _ _ (h.mono_part ⦋n⦌) (h.isLocal_part ⦋n⦌)
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := h.mem_range n s y ⟨x, hy.symm⟩
    exact ⟨b, injective_app_of_mono (α.app (element s)) K l ((h.app_comp s b).symm.trans hy)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, h.app_comp s b⟩

/-- The part and the smaller member of a face are those in it. -/
theorem parts_face (h : RelativeOver α₂ α γ φ) (h' : MeetsOver α) {n : ℕ} (s : T _⦋n + 1⦌)
    (i : Fin (n + 2)) {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : ((P.obj (element (T.δ i s))).obj K).obj l) :
    (parts α φ s).Mem (((P.map (face s i)).app K).app l y) ↔ (parts α φ (T.δ i s)).Mem y := by
  refine ⟨?_, ?_⟩
  · rintro (⟨z, hz⟩ | hy)
    · have := h'.mono_δ n s i
      rcases h.mem_face n s i z ⟨y, hz.symm⟩ with ⟨b, rfl⟩ | ⟨z', rfl⟩
      · exact Or.inr (h'.mem_range n s i y ⟨_, (h.app_comp s b).symm.trans hz⟩)
      · exact Or.inl ⟨z', injective_app_of_mono (P.map (face s i)) K l
          ((face_app_member s i z').symm.trans hz)⟩
    · exact Or.inr (h'.mem_range n s i y hy)
  · rintro (⟨z, rfl⟩ | ⟨x, rfl⟩)
    · exact Or.inl ⟨_, face_app_member s i z⟩
    · exact Or.inr ⟨_, (face_app_part s i x).symm⟩

/-- **The part, the smaller member and faces** are included by a local map. -/
theorem isLocal_ι_faces (h : RelativeOver α₂ α γ φ) (h' : MeetsOver α) :
    ∀ (n : ℕ) (s : T _⦋n + 1⦌) (S : Finset (Fin (n + 2))), IsLocal (faces α φ s S).ι := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro s S
  induction S using Finset.induction with
  | empty =>
    rw [show faces α φ s ∅ = parts α φ s from Sub.ext fun z ↦
      ⟨fun hz ↦ hz.elim id fun ⟨i, _⟩ ↦ absurd i.2 (Finset.notMem_empty _), Or.inl⟩]
    exact h.isLocal_ι_parts h' s
  | @insert i S hi ih =>
    have hle : faces α φ s S ≤ faces α φ s (insert i S) := fun _ _ _ hz ↦
      hz.imp id fun ⟨j, hj⟩ ↦ ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, hj⟩
    refine IsLocal.of_comp_left ?_ (show IsLocal (Sub.homOfLE hle ≫ _) from
      (Sub.homOfLE_ι hle).symm ▸ ih)
    have := h'.mono_δ n s i
    refine Sub.isLocal_of_attach (P.map (face s i)) hle
      (fun y ↦ Or.inr ⟨⟨i, Finset.mem_insert_self i S⟩, y, rfl⟩) (fun z hz ↦ ?_)
      (fun y y' _ _ e ↦ injective_app_of_mono _ _ _ e) ?_
    · rcases hz with hz | ⟨⟨j, hj⟩, hz⟩
      · exact Or.inl (Or.inl hz)
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact Or.inr hz
        · exact Or.inl (Or.inr ⟨⟨j, hj⟩, hz⟩)
    obtain _ | m := n
    · rw [show Sub.preimage (P.map (face s i)) (faces α φ s S) = parts α φ (T.δ i s) from
        Sub.ext fun {K l} y ↦ ⟨?_, fun hy ↦ Or.inl ((h.parts_face h' s i y).2 hy)⟩]
      · exact h.isLocal_ι_parts h' _
      · rintro (hy | ⟨⟨j, hj⟩, y', hy⟩)
        · exact (h.parts_face h' s i y).1 hy
        · exact Or.inr (h.mem_end s (by rintro rfl; exact hi hj) y y' hy.symm)
    rw [show Sub.preimage (P.map (face s i)) (faces α φ s S) =
      faces α φ (T.δ i s) (Finset.univ.filter fun a ↦ i.succAbove a ∈ S) from
      Sub.ext fun {K l} y ↦ ⟨?_, ?_⟩]
    · exact IH m (Nat.lt_succ_self m) _ _
    · rintro (hy | ⟨⟨j, hj⟩, y', hy⟩)
      · exact Or.inl ((h.parts_face h' s i y).1 hy)
      · obtain ⟨a, b, s', h₁, h₂, hab, -, z, hz, -⟩ :=
          h'.exists_common_face s (i := i) (j := j) (by rintro rfl; exact hi hj) hy.symm
        subst h₁
        exact Or.inr ⟨⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab ▸ hj⟩⟩, z, hz⟩
    · rintro (hy | ⟨⟨a, ha⟩, z, rfl⟩)
      · exact Or.inl ((h.parts_face h' s i y).2 hy)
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

/-- A simplex of maps out of members at an image of it. -/
theorem yonedaEquiv_map_comp {X : SSet.{0}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (w : Δ[n] ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ w) = X.map f.op (SSet.yonedaEquiv w) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective w
  refine (congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_naturality_left f x)).trans ?_
  refine (Equiv.apply_symm_apply _ _).trans ?_
  exact congrArg (X.map f.op) (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm

/-- Restriction to the smaller members and restriction to the part agree on the smaller part. -/
theorem restrict_value (h : RelativeOver α₂ α γ φ) (Z : Diagram N) :
    singOverRestrict φ Z ≫ singOverValue Z α₂ = singOverValue Z α ≫ singMap γ Z := by
  ext L x
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.map) (h.comp (element x.base))).trans
    (Category.assoc _ _ _)) :)

/-- **Restriction to the smaller members and to the part.** -/
def restriction (h : RelativeOver α₂ α γ φ) (Z : Diagram N) :
    singOver P Z ⟶ pullback (singOverValue Z α₂) (singMap γ Z) :=
  pullback.lift (singOverRestrict φ Z) (singOverValue Z α) (h.restrict_value Z)

/-- A map on a face with the given values on the part has them at points of the part there. -/
theorem value_eq_of_part (h' : MeetsOver α) {Z : Diagram N} {n : ℕ} {s : T _⦋n + 1⦌}
    {i : Fin (n + 2)} {g₀ : G.obj ⦋n + 1⦌ ⟶ Z} {ψ : P.obj (element (T.δ i s)) ⟶ Z}
    (hψ : α.app (element (T.δ i s)) ≫ ψ = G.map (δ i) ≫ g₀)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((G.obj ⦋n + 1⦌).obj K).obj l) (y : ((P.obj (element (T.δ i s))).obj K).obj l)
    (e : ((α.app (element s)).app K).app l a = ((P.map (face s i)).app K).app l y) :
    (g₀.app K).app l a = (ψ.app K).app l y := by
  have := h'.mono (element s)
  obtain ⟨a', rfl⟩ := h'.mem_range n s i y ⟨a, e⟩
  obtain rfl : a = ((G.map (δ i)).app K).app l a' :=
    injective_app_of_mono (α.app (element s)) K l (e.trans (face_app_part s i a'))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hψ K) l) a').symm

/-- Maps on the part and the smaller member agreeing on the smaller part agree where these meet. -/
theorem value_eq_of_member (h : RelativeOver α₂ α γ φ) (h' : MeetsOver α) {Z : Diagram N} {n : ℕ}
    {s : T _⦋n⦌} {g : P₂.obj (element s) ⟶ Z} {g₀ : G.obj ⦋n⦌ ⟶ Z}
    (hagree : α₂.app (element s) ≫ g = γ.app ⦋n⦌ ≫ g₀) {K : (Fin N → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (y : ((P₂.obj (element s)).obj K).obj l)
    (a : ((G.obj ⦋n⦌).obj K).obj l)
    (e : ((φ.app (element s)).app K).app l y = ((α.app (element s)).app K).app l a) :
    (g.app K).app l y = (g₀.app K).app l a := by
  have := h'.mono (element s)
  obtain ⟨b, rfl⟩ := h.mem_range n s y ⟨a, e.symm⟩
  obtain rfl : ((γ.app ⦋n⦌).app K).app l b = a :=
    injective_app_of_mono (α.app (element s)) K l ((h.app_comp s b).symm.trans e)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hagree K) l) b

/-- Maps on the part and the smaller member of a vertex extend to the member. -/
theorem exists_extension_vertex (h : RelativeOver α₂ α γ φ) (h' : MeetsOver α) {Z : Diagram N}
    (hZ : IsTarget Z) {s : T _⦋0⦌} (g : P₂.obj (element s) ⟶ Z) (g₀ : G.obj ⦋0⦌ ⟶ Z)
    (hagree : α₂.app (element s) ≫ g = γ.app ⦋0⦌ ≫ g₀) :
    ∃ M : P.obj (element s) ⟶ Z, φ.app (element s) ≫ M = g ∧ α.app (element s) ≫ M = g₀ := by
  let Q : Bool → Diagram N := fun o ↦ bif o then P₂.obj (element s) else G.obj ⦋0⦌
  let f : ∀ o, Q o ⟶ P.obj (element s) := fun o ↦ match o with
    | true => φ.app (element s)
    | false => α.app (element s)
  let t : ∀ o, Q o ⟶ Z := fun o ↦ match o with
    | true => g
    | false => g₀
  obtain ⟨L, hL⟩ := exists_desc_images f (parts α φ s)
    (fun o {K l} y ↦ match o with
      | true => Or.inl ⟨y, rfl⟩
      | false => Or.inr ⟨y, rfl⟩)
    (fun z hz ↦ hz.elim (fun ⟨y, hy⟩ ↦ ⟨true, y, hy⟩) fun ⟨y, hy⟩ ↦ ⟨false, y, hy⟩)
    t (fun o o' {K l} y y' e ↦ match o, o' with
      | true, true => congrArg ((g.app K).app l)
          (@injective_app_of_mono _ _ _ _ (h.mono _) K l _ _ e)
      | false, false => congrArg ((g₀.app K).app l)
          (@injective_app_of_mono _ _ _ _ (h'.mono _) K l _ _ e)
      | true, false => h.value_eq_of_member h' hagree y y' e
      | false, true => (h.value_eq_of_member h' hagree y' y e.symm).symm)
  obtain ⟨M, hM⟩ := (h.isLocal_ι_parts h' s).exists_extension hZ L
  exact ⟨M, Eq.trans (by rw [← hM]; rfl) (hL true), Eq.trans (by rw [← hM]; rfl) (hL false)⟩

/-- Maps on the part, the smaller member and the faces which agree where these meet extend to the
member. -/
theorem exists_extension_simplex (h : RelativeOver α₂ α γ φ) (h' : MeetsOver α) {Z : Diagram N}
    (hZ : IsTarget Z) {n : ℕ} {s : T _⦋n + 1⦌} (g : P₂.obj (element s) ⟶ Z)
    (g₀ : G.obj ⦋n + 1⦌ ⟶ Z) (hagree : α₂.app (element s) ≫ g = γ.app ⦋n + 1⦌ ≫ g₀)
    (ψ : ∀ i, P.obj (element (T.δ i s)) ⟶ Z)
    (hpart : ∀ i, φ.app (element (T.δ i s)) ≫ ψ i = P₂.map (face s i) ≫ g)
    (hpart₀ : ∀ i, α.app (element (T.δ i s)) ≫ ψ i = G.map (δ i) ≫ g₀)
    (hface : ∀ (i j : Fin (n + 2)) {K : (Fin N → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (y : ((P.obj (element (T.δ i s))).obj K).obj l)
      (y' : ((P.obj (element (T.δ j s))).obj K).obj l),
      ((P.map (face s i)).app K).app l y = ((P.map (face s j)).app K).app l y' →
        ((ψ i).app K).app l y = ((ψ j).app K).app l y') :
    ∃ M : P.obj (element s) ⟶ Z, φ.app (element s) ≫ M = g ∧ α.app (element s) ≫ M = g₀ ∧
      ∀ i, P.map (face s i) ≫ M = ψ i := by
  have hfix : ∀ i {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y₂ : ((P₂.obj (element s)).obj K).obj l) (y : ((P.obj (element (T.δ i s))).obj K).obj l),
      ((φ.app (element s)).app K).app l y₂ = ((P.map (face s i)).app K).app l y →
        (g.app K).app l y₂ = ((ψ i).app K).app l y := by
    intro i K l y₂ y e
    rcases h.mem_face n s i y₂ ⟨y, e.symm⟩ with ⟨b, rfl⟩ | ⟨z, rfl⟩
    · exact (h.value_eq_of_member h' hagree _ _ (h.app_comp s b)).trans
        (value_eq_of_part h' (hpart₀ i) _ y ((h.app_comp s b).symm.trans e))
    · have := h'.mono_δ n s i
      obtain rfl : ((φ.app (element (T.δ i s))).app K).app l z = y :=
        injective_app_of_mono (P.map (face s i)) K l ((face_app_member s i z).symm.trans e)
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (hpart i) K) l) z).symm
  let Q : Option (Option (Fin (n + 2))) → Diagram N := fun o ↦
    o.elim (P₂.obj (element s))
      fun o ↦ o.elim (G.obj ⦋n + 1⦌) fun i ↦ P.obj (element (T.δ i s))
  let f : ∀ o, Q o ⟶ P.obj (element s) := fun o ↦ match o with
    | none => φ.app (element s)
    | some none => α.app (element s)
    | some (some i) => P.map (face s i)
  let t : ∀ o, Q o ⟶ Z := fun o ↦ match o with
    | none => g
    | some none => g₀
    | some (some i) => ψ i
  obtain ⟨L, hL⟩ := exists_desc_images f (faces α φ s Finset.univ)
    (fun o {K l} y ↦ match o with
      | none => Or.inl (Or.inl ⟨y, rfl⟩)
      | some none => Or.inl (Or.inr ⟨y, rfl⟩)
      | some (some i) => Or.inr ⟨⟨i, Finset.mem_univ i⟩, y, rfl⟩)
    (fun z hz ↦ hz.elim
      (fun hz ↦ hz.elim (fun ⟨y, hy⟩ ↦ ⟨none, y, hy⟩) fun ⟨y, hy⟩ ↦ ⟨some none, y, hy⟩)
      fun ⟨i, y, hy⟩ ↦ ⟨some (some i.1), y, hy⟩)
    t (fun o o' {K l} y y' e ↦ match o, o' with
      | none, none => congrArg ((g.app K).app l)
          (@injective_app_of_mono _ _ _ _ (h.mono _) K l _ _ e)
      | some none, some none => congrArg ((g₀.app K).app l)
          (@injective_app_of_mono _ _ _ _ (h'.mono _) K l _ _ e)
      | none, some none => h.value_eq_of_member h' hagree y y' e
      | some none, none => (h.value_eq_of_member h' hagree y' y e.symm).symm
      | none, some (some i) => hfix i y y' e
      | some (some i), none => (hfix i y' y e.symm).symm
      | some none, some (some i) => value_eq_of_part h' (hpart₀ i) y y' e
      | some (some i), some none => (value_eq_of_part h' (hpart₀ i) y' y e.symm).symm
      | some (some i), some (some j) => hface i j y y' e)
  obtain ⟨M, hM⟩ := (h.isLocal_ι_faces h' n s Finset.univ).exists_extension hZ L
  exact ⟨M, Eq.trans (by rw [← hM]; rfl) (hL none), Eq.trans (by rw [← hM]; rfl) (hL (some none)),
    fun i ↦ Eq.trans (by rw [← hM]; rfl) (hL (some (some i)))⟩

/-- The value at the part of the simplex of a map out of a member. -/
theorem yonedaEquiv_symm_value {Z : Diagram N} {n : ℕ} (x : OverSimplex P Z (op ⦋n⦌)) :
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ singOverValue Z α) =
      α.app (element x.base) ≫ x.map :=
  (SSet.yonedaEquiv_comp _ _).trans (congrArg ((singOverValue Z α).app (op ⦋n⦌))
    (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := singOver P Z)) x))

/-- The restriction of the simplex of a map out of a member. -/
theorem yonedaEquiv_symm_restrict {Z : Diagram N} {n : ℕ} (x : OverSimplex P Z (op ⦋n⦌))
    {g : P₂.obj (element x.base) ⟶ Z} (hg : φ.app (element x.base) ≫ x.map = g) :
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ singOverRestrict φ Z) =
      (⟨x.base, g⟩ : OverSimplex P₂ Z (op ⦋n⦌)) :=
  ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((singOverRestrict φ Z).app (op ⦋n⦌))
    (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := singOver P Z)) x))).trans
      (congrArg (OverSimplex.mk x.base) hg)

/-- **Restriction to the smaller members and to the part is a trivial fibration.** -/
theorem rlp_restriction (h : RelativeOver α₂ α γ φ) (h' : MeetsOver α) {Z : Diagram N}
    (hZ : IsTarget Z) : (MorphismProperty.monomorphisms SSet.{0}).rlp (h.restriction Z) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  let w := SSet.yonedaEquiv (v ≫ pullback.fst _ _)
  let s : T _⦋n⦌ := w.base
  let g : P₂.obj (element s) ⟶ Z := w.map
  let g₀ : G.obj ⦋n⦌ ⟶ Z := Local.singEquiv (v ≫ pullback.snd _ _)
  have hagree : α₂.app (element s) ≫ g = γ.app ⦋n⦌ ≫ g₀ := by
    have e := congrArg SSet.yonedaEquiv (congrArg (v ≫ ·)
      (pullback.condition (f := singOverValue Z α₂) (g := singMap γ Z)))
    simp only [← Category.assoc] at e
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at e
    exact e
  cases n with
  | zero =>
    obtain ⟨M, hM, hM₀⟩ := h.exists_extension_vertex h' hZ g g₀ hagree
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm ⟨s, M⟩, SSet.boundary.hom_ext₀,
      pullback.hom_ext ?_ ?_⟩
    · refine SSet.yonedaEquiv.injective ?_
      rw [Category.assoc, restriction, pullback.lift_fst]
      exact yonedaEquiv_symm_restrict (⟨s, M⟩ : OverSimplex P Z _) hM
    · refine SSet.yonedaEquiv.injective ?_
      rw [Category.assoc, restriction, pullback.lift_snd]
      exact (yonedaEquiv_symm_value (⟨s, M⟩ : OverSimplex P Z _)).trans hM₀
  | succ n =>
    let x (i : Fin (n + 2)) : OverSimplex P Z (op ⦋n⦌) :=
      SSet.yonedaEquiv (SSet.boundary.ι i ≫ u)
    have hsq : ∀ i, (SSet.boundary.ι i ≫ u) ≫ h.restriction Z =
        SSet.stdSimplex.map (δ i) ≫ v := fun i ↦ by
      rw [Category.assoc, sq.w, ← Category.assoc, SSet.boundary.ι_ι]
      rfl
    have hx : ∀ i, (singOverRestrict φ Z).app (op ⦋n⦌) (x i) = (singOver P₂ Z).map (δ i).op w :=
      fun i ↦ by
        refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (yonedaEquiv_map_comp (δ i) _))
        rw [← Category.assoc, ← hsq i, restriction, Category.assoc _ _ (pullback.fst _ _),
          pullback.lift_fst]
    have hx₀ : ∀ i, (singOverValue Z α).app (op ⦋n⦌) (x i) = G.map (δ i) ≫ g₀ := fun i ↦ by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (Local.singEquiv_map_comp (δ i) _))
      rw [← Category.assoc, ← hsq i, restriction, Category.assoc _ _ (pullback.snd _ _),
        pullback.lift_snd]
      rfl
    have hb : ∀ i, T.map (𝟙 (op ⦋n⦌)) (x i).base = T.δ i s := fun i ↦
      (T.map_id_apply _ _).trans (congrArg OverSimplex.base (hx i) :)
    let ψ (i : Fin (n + 2)) : P.obj (element (T.δ i s)) ⟶ Z := (x i).read (𝟙 _) (hb i)
    have hpart : ∀ i, φ.app (element (T.δ i s)) ≫ ψ i = P₂.map (face s i) ≫ g := fun i ↦ by
      have e := OverSimplex.read_congr (𝟙 _) (𝟙 _)
        (congrArg ((singOver P₂ Z).map (𝟙 (op ⦋n⦌))) (hx i))
        (s := T.δ i s) (hb i :) (by change T.map (𝟙 _) (T.map (δ i).op s) = _; simp; rfl)
      refine Eq.trans ?_ (e.trans ?_)
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (φ.naturality (elementMap (𝟙 _)
          (hb i))).symm).trans (Category.assoc _ _ _))
      · exact (w.map_read (δ i).op (𝟙 _) rfl _ (by simp; rfl)).trans
          (OverSimplex.read_eq _ (Category.comp_id _) _ rfl)
    have hpart₀ : ∀ i, α.app (element (T.δ i s)) ≫ ψ i = G.map (δ i) ≫ g₀ := fun i ↦ by
      refine Eq.trans ?_ (hx₀ i :)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (x i).map)
        (α.naturality (elementMap (𝟙 (op ⦋n⦌)) (hb i))).symm).trans ?_)
      exact congrArg (· ≫ (x i).map)
        ((congrArg (· ≫ α.app _) (G.map_id ⦋n⦌)).trans (Category.id_comp _))
    have hface : ∀ (i j : Fin (n + 2)) {K : (Fin N → SimplexCategory)ᵒᵖ}
        {l : SimplexCategoryᵒᵖ} (y : ((P.obj (element (T.δ i s))).obj K).obj l)
        (y' : ((P.obj (element (T.δ j s))).obj K).obj l),
        ((P.map (face s i)).app K).app l y = ((P.map (face s j)).app K).app l y' →
          ((ψ i).app K).app l y = ((ψ j).app K).app l y' := by
      intro i j K l y y' e
      by_cases hij : i = j
      · subst hij
        have := h'.mono_δ n s i
        rw [injective_app_of_mono _ K l e]
      obtain _ | m := n
      · obtain ⟨a, rfl⟩ := h.mem_end s hij y y' e
        exact (value_eq_of_part h' (hpart₀ i) _ _ (face_app_part s i a).symm).symm.trans
          (value_eq_of_part h' (hpart₀ j) _ y' ((face_app_part s i a).symm.trans e))
      refine h'.read_app_eq_of_meet s (hb i) (hb j) (fun a b hab ↦ ?_) hij e
      refine (yonedaEquiv_map_comp (δ a) _).symm.trans
        (Eq.trans ?_ (yonedaEquiv_map_comp (δ b) _))
      refine congrArg SSet.yonedaEquiv ?_
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ u) ((cancel_mono (∂Δ[m + 2] : SSet.Subcomplex _).ι).1 ?_)
      rw [Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      exact ((SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ hab)).trans
        (SSet.stdSimplex.map_comp _ _)
    obtain ⟨M, hM, hM₀, hMi⟩ := h.exists_extension_simplex h' hZ g g₀ hagree ψ hpart hpart₀ hface
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm ⟨s, M⟩, ?_, pullback.hom_ext ?_ ?_⟩
    · refine SSet.boundary.hom_ext fun i ↦ SSet.yonedaEquiv.injective ?_
      rw [SSet.boundary.ι_ι_assoc, show SSet.stdSimplex.δ i = SSet.stdSimplex.map (δ i) from rfl,
        yonedaEquiv_map_comp]
      refine (congrArg ((singOver P Z).map (δ i).op) (Equiv.apply_symm_apply SSet.yonedaEquiv
        (⟨s, M⟩ : OverSimplex P Z _))).trans ?_
      symm
      refine OverSimplex.ext' ((T.map_id_apply _ _).symm.trans (hb i)) ?_
      exact (hMi i).symm
    · refine SSet.yonedaEquiv.injective ?_
      rw [Category.assoc, restriction, pullback.lift_fst]
      exact yonedaEquiv_symm_restrict (⟨s, M⟩ : OverSimplex P Z _) hM
    · refine SSet.yonedaEquiv.injective ?_
      rw [Category.assoc, restriction, pullback.lift_snd]
      exact (yonedaEquiv_symm_value (⟨s, M⟩ : OverSimplex P Z _)).trans hM₀

end RelativeOver

end TangleGeneral.Glued
