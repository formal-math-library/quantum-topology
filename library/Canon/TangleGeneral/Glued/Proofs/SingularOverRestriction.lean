import Canon.TangleGeneral.Glued.Proofs.SingularOverFibration

/-!
# Restriction to a part of the members is a fibration

Let two families of diagrams over the simplices of a base include naturally by monomorphisms, one
in the other, compatibly with a part on which both families have faces meeting as those of a
simplex do.  If a point of the smaller member lies in a face of the larger only when it lies in
that face or in the part, restriction of the maps out of the members is a Kan fibration: a horn is
extended along the union of the smaller member and faces of the larger, which is local in it.  A
family over a base is restricted to one over another along a map of bases.

## Main definitions

* `TangleGeneral.Glued.singOverRestrict φ Z`: restriction along a natural map of members.
* `TangleGeneral.Glued.singOverComap q P Z`: the maps out of a family restricted along `q`.
* `TangleGeneral.Glued.RestrictsOver α₂ α φ`: the smaller members meet the faces only as faces.

## Main results

* `TangleGeneral.Glued.MeetsOver.comap`: faces still meet over the part after restricting.
* `TangleGeneral.Glued.isPullback_singOverComap`: maps out of a restricted family.
* `TangleGeneral.Glued.RestrictsOver.fibration`: **restriction is a Kan fibration.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplexCategory
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open TangleGeneral.Local (Diagram Sub IsLocal IsTarget injective_app_of_mono)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T E : SSet.{0}} {G : SimplexCategory ⥤ Diagram N}

section Comap

variable (q : E ⟶ T) (P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N)

/-- A family over `T` restricted along `q`. -/
abbrev comapMembers : (Functor.Elements E)ᵒᵖ ⥤ Diagram N :=
  (CategoryOfElements.map q).op ⋙ P

variable (Z : Diagram N)

/-- The maps out of a restricted family, as maps out of the members. -/
def singOverComap : singOver (comapMembers q P) Z ⟶ singOver P Z where
  app L := ↾fun x ↦ ⟨q.app L x.base, x.map⟩
  naturality L L' θ := by
    ext x
    let y : OverSimplex (comapMembers q P) Z L := x
    refine OverSimplex.ext' ?_ ?_
    · exact NatTrans.naturality_apply q θ y.base
    exact OverSimplex.map_read (P := P) (⟨q.app L y.base, y.map⟩ : OverSimplex P Z L) θ (𝟙 L')
      (s := q.app L' (E.map θ y.base)) (NatTrans.naturality_apply q θ y.base).symm
      (s' := T.map θ (q.app L y.base)) (by simp) (by simp) |>.trans
        (OverSimplex.read_eq _ (Category.comp_id θ) _ _)

/-- **Maps out of a restricted family** are those out of the members with a simplex over theirs. -/
theorem isPullback_singOverComap :
    IsPullback (singOverComap q P Z) (singOverLabel (comapMembers q P) Z)
      (singOverLabel P Z) q := by
  refine IsPullback.of_forall_isPullback_app fun L ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨rfl, ?_, ?_⟩
  · rintro ⟨s, f⟩ ⟨s', f'⟩ ⟨h₁, h₂⟩
    obtain rfl : s = s' := h₂
    have h₃ : f = f' := eq_of_heq (OverSimplex.mk.inj (h₁ : (⟨q.app L s, f⟩ : OverSimplex P Z L) =
      ⟨q.app L s, f'⟩)).2
    rw [h₃]
  · rintro ⟨t, f⟩ s (h : t = q.app L s)
    subst h
    exact ⟨⟨s, f⟩, rfl, rfl⟩

variable {q P}

/-- Faces meet over the part after restricting along a map of bases. -/
theorem MeetsOver.comap {α : elementDegree T ⋙ G ⟶ P} (h : MeetsOver α) :
    MeetsOver (G := G) (P := comapMembers q P)
      (Functor.whiskerLeft (CategoryOfElements.map q).op α) where
  mono e := h.mono _
  mono_δ n s i := by
    have key : ∀ (t : T _⦋n⦌) (e : T.map (δ i).op (q.app _ s) = t),
        Mono (P.map (elementMap (δ i).op e)) := by
      rintro _ rfl
      exact h.mono_δ n _ i
    exact key _ (NatTrans.naturality_apply q (δ i).op s).symm
  mem_range n s i {K l} y hy := by
    have key : ∀ (t : T _⦋n⦌) (e : T.map (δ i).op (q.app _ s) = t)
        (y : ((P.obj (element t)).obj K).obj l),
        (Sub.range (α.app (element (q.app _ s)))).Mem
          (((P.map (elementMap (δ i).op e)).app K).app l y) →
            (Sub.range (α.app (element t))).Mem y := by
      rintro _ rfl y hy
      exact h.mem_range n _ i y hy
    exact key _ (NatTrans.naturality_apply q (δ i).op s).symm y hy
  exists_face n i j hij s s' h₁ h₂ {K l} y y' e := by
    have key : ∀ (t₁ t₂ : T _⦋n + 1⦌) (e₁ : T.map (δ i.castSucc).op (q.app _ s) = t₁)
        (e₂ : T.map (δ j.succ).op (q.app _ s) = t₂)
        (g₁ : T.map (δ j).op t₁ = q.app _ s') (g₂ : T.map (δ i).op t₂ = q.app _ s')
        (y : ((P.obj (element t₁)).obj K).obj l) (y' : ((P.obj (element t₂)).obj K).obj l),
        ((P.map (elementMap (δ i.castSucc).op e₁)).app K).app l y =
          ((P.map (elementMap (δ j.succ).op e₂)).app K).app l y' →
        ∃ z, ((P.map (elementMap (δ j).op g₁)).app K).app l z = y ∧
          ((P.map (elementMap (δ i).op g₂)).app K).app l z = y' := by
      rintro _ _ rfl rfl g₁ g₂ y y' e
      exact h.exists_face n i j hij _ _ g₁ g₂ y y' e
    exact key _ _ (NatTrans.naturality_apply q (δ i.castSucc).op s).symm
      (NatTrans.naturality_apply q (δ j.succ).op s).symm
      ((NatTrans.naturality_apply q (δ j).op _).symm.trans (congrArg (q.app _) h₁))
      ((NatTrans.naturality_apply q (δ i).op _).symm.trans (congrArg (q.app _) h₂)) y y' e
  local_δ n s i := by
    have key : ∀ (t : T _⦋n⦌) (e : T.map (δ i).op (q.app _ s) = t),
        IsLocal (P.map (elementMap (δ i).op e)) := by
      rintro _ rfl
      exact h.local_δ n _ i
    exact key _ (NatTrans.naturality_apply q (δ i).op s).symm
  local_part := h.local_part

end Comap

variable {P₂ P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N}

/-- Restriction of the maps out of the members along a natural map of members. -/
def singOverRestrict (φ : P₂ ⟶ P) (Z : Diagram N) : singOver P Z ⟶ singOver P₂ Z where
  app L := ↾fun x ↦ ⟨x.base, φ.app (element x.base) ≫ x.map⟩
  naturality L L' θ := by
    ext x
    refine OverSimplex.ext' rfl ((OverSimplex.read_id
      (⟨T.map θ x.base, φ.app (element (T.map θ x.base)) ≫ x.read θ rfl⟩ :
        OverSimplex P₂ Z L') (T.map_id_apply L' _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.map)
      (φ.naturality (elementMap θ (show T.map θ x.base = T.map θ x.base from rfl))).symm).trans
        (Category.assoc _ _ _))

/-- The smaller members meet the faces and the part of the larger only as their faces and their
part do. -/
structure RestrictsOver (α₂ : elementDegree T ⋙ G ⟶ P₂) (α : elementDegree T ⋙ G ⟶ P)
    (φ : P₂ ⟶ P) : Prop where
  /-- The part is the same. -/
  comp : ∀ e, α₂.app e ≫ φ.app e = α.app e
  /-- The smaller members are included by monomorphisms. -/
  mono : ∀ e, Mono (φ.app e)
  /-- A point in the part is in the part. -/
  mem_range : ∀ n (s : T _⦋n⦌) {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : ((P₂.obj (element s)).obj K).obj l),
    (Sub.range (α.app (element s))).Mem (((φ.app (element s)).app K).app l y) →
      (Sub.range (α₂.app (element s))).Mem y
  /-- A point in a face is in that face or in the part. -/
  mem_face : ∀ n (s : T _⦋n + 1⦌) (i : Fin (n + 2)) {K : (Fin N → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (y : ((P₂.obj (element s)).obj K).obj l),
    (Sub.range (P.map (face s i))).Mem (((φ.app (element s)).app K).app l y) →
      (Sub.union (Sub.range (α₂.app (element s))) (Sub.range (P₂.map (face s i)))).Mem y

namespace RestrictsOver

variable {α₂ : elementDegree T ⋙ G ⟶ P₂} {α : elementDegree T ⋙ G ⟶ P} {φ : P₂ ⟶ P}

/-- The smaller members meet the larger only so after restricting along a map of bases. -/
theorem comap (h : RestrictsOver α₂ α φ) (q : E ⟶ T) :
    RestrictsOver (G := G) (P₂ := comapMembers q P₂) (P := comapMembers q P)
      (Functor.whiskerLeft (CategoryOfElements.map q).op α₂)
      (Functor.whiskerLeft (CategoryOfElements.map q).op α)
      (Functor.whiskerLeft (CategoryOfElements.map q).op φ) where
  comp e := h.comp _
  mono e := h.mono _
  mem_range n s := h.mem_range n _
  mem_face n s i {K l} y hy := by
    have key : ∀ (t : T _⦋n⦌) (e : T.map (δ i).op (q.app _ s) = t),
        (Sub.range (P.map (elementMap (δ i).op e))).Mem
          (((φ.app (element (q.app _ s))).app K).app l y) →
          (Sub.union (Sub.range (α₂.app (element (q.app _ s))))
            (Sub.range (P₂.map (elementMap (δ i).op e)))).Mem y := by
      rintro _ rfl hy
      exact h.mem_face n _ i y hy
    exact key _ (NatTrans.naturality_apply q (δ i).op s).symm hy

/-- The smaller member and some faces of the larger. -/
def members (φ : P₂ ⟶ P) {n : ℕ} (s : T _⦋n + 1⦌) (S : Finset (Fin (n + 2))) :
    Sub (P.obj (element s)) :=
  Sub.union (Sub.range (φ.app (element s))) (Sub.iUnion fun i : S ↦ Sub.range (P.map (face s i.1)))

/-- **The smaller member and some but not all faces** are included by a local map. -/
theorem isLocal_ι_members (h : RestrictsOver α₂ α φ) (h₂ : MeetsOver α₂) (h' : MeetsOver α)
    {n : ℕ} (s : T _⦋n + 1⦌) {S : Finset (Fin (n + 2))} (hS : S.Nonempty)
    (hne : S ≠ Finset.univ) : IsLocal (members φ s S).ι := by
  have := h.mono (element s)
  have hα : ∀ {K l} (x : ((G.obj ⦋n + 1⦌).obj K).obj l),
      ((φ.app (element s)).app K).app l (((α₂.app (element s)).app K).app l x) =
        ((α.app (element s)).app K).app l x := fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h.comp (element s)) _) _) x
  have hface : ∀ i {K l} (z : ((P₂.obj (element (T.δ i s))).obj K).obj l),
      ((φ.app (element s)).app K).app l (((P₂.map (face s i)).app K).app l z) =
        ((P.map (face s i)).app K).app l (((φ.app (element (T.δ i s))).app K).app l z) :=
    fun i K l z ↦ ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (φ.naturality (face s i)) K) l) z
  have hle : MeetsOver.faces α s S ≤ members φ s S := fun _ _ _ hz ↦
    hz.imp (fun ⟨x, hx⟩ ↦ ⟨_, (hα x).trans hx⟩) id
  refine IsLocal.of_comp_left ?_ (show IsLocal (Sub.homOfLE hle ≫ _) from
    (Sub.homOfLE_ι hle).symm ▸ h'.isLocal_ι_faces n s S hS hne)
  refine Sub.isLocal_of_attach (φ.app (element s)) hle (fun y ↦ Or.inl ⟨y, rfl⟩)
    (fun z hz ↦ hz.elim (fun hz ↦ Or.inr hz) fun hz ↦ Or.inl (Or.inr hz))
    (fun y y' _ _ e ↦ injective_app_of_mono _ _ _ e) ?_
  rw [show Sub.preimage (φ.app (element s)) (MeetsOver.faces α s S) = MeetsOver.faces α₂ s S from
    Sub.ext fun {K l} y ↦ ⟨?_, ?_⟩]
  · exact h₂.isLocal_ι_faces n s S hS hne
  · rintro (hy | ⟨i, hy⟩)
    · exact Or.inl (h.mem_range (n + 1) s y hy)
    · exact (h.mem_face n s i.1 y hy).imp id fun hy ↦ ⟨i, hy⟩
  · rintro (⟨x, rfl⟩ | ⟨i, z, rfl⟩)
    · exact Or.inl ⟨x, (hα x).symm⟩
    · exact Or.inr ⟨i, _, (hface i.1 z).symm⟩

/-- **Restriction is a Kan fibration.** -/
theorem fibration (h : RestrictsOver α₂ α φ) (h₂ : MeetsOver α₂) (h' : MeetsOver α)
    {Z : Diagram N} (hZ : IsTarget Z) : Fibration (singOverRestrict φ Z) := by
  rw [fibration_iff]
  intro _ _ j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {u w} sq ↦ ?_⟩
  let s : T _⦋n + 1⦌ := (SSet.yonedaEquiv w).base
  let g : P₂.obj (element s) ⟶ Z := (SSet.yonedaEquiv w).map
  let x (j : Fin (n + 2)) (hj : j ≠ k) : OverSimplex P Z (op ⦋n⦌) :=
    u.app (op ⦋n⦌) (SSet.horn.face k j hj)
  have hx : ∀ j hj, (singOverRestrict φ Z).app (op ⦋n⦌) (x j hj) =
      (singOver P₂ Z).map (δ j).op (SSet.yonedaEquiv w) := fun j hj ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋n⦌))
      (SSet.horn.face k j hj)).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply w (δ j).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)))
    refine congrArg (w.app (op ⦋n⦌)) ?_
    rw [SSet.stdSimplex.map_objEquiv_symm]
    exact SSet.stdSimplex.objEquiv.injective (by simp [SSet.horn.face]; rfl)
  have hb : ∀ j hj, T.map (𝟙 (op ⦋n⦌)) (x j hj).base = T.δ j s := fun j hj ↦
    (T.map_id_apply _ _).trans (congrArg OverSimplex.base (hx j hj) :)
  let ψ (j : {j // j ∈ Finset.univ.erase k}) : P.obj (element (T.δ j.1 s)) ⟶ Z :=
    (x j.1 (Finset.ne_of_mem_erase j.2)).read (𝟙 _) (hb _ _)
  have hpart : ∀ (j : {j // j ∈ Finset.univ.erase k}),
      φ.app (element (T.δ j.1 s)) ≫ ψ j = P₂.map (face s j.1) ≫ g := fun j ↦ by
    have e := OverSimplex.read_congr (𝟙 _) (𝟙 _)
      (congrArg ((singOver P₂ Z).map (𝟙 (op ⦋n⦌))) (hx j.1 (Finset.ne_of_mem_erase j.2)))
      (s := T.δ j.1 s) (hb j.1 (Finset.ne_of_mem_erase j.2) :)
      (by change T.map (𝟙 _) (T.map (δ j.1).op s) = _; simp; rfl)
    refine Eq.trans ?_ (e.trans ?_)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (φ.naturality (elementMap (𝟙 _)
        (hb j.1 (Finset.ne_of_mem_erase j.2)))).symm).trans (Category.assoc _ _ _))
    · exact ((SSet.yonedaEquiv w).map_read (δ j.1).op (𝟙 _) rfl _ (by simp; rfl)).trans
        (OverSimplex.read_eq _ (Category.comp_id _) _ rfl)
  let Q : Option {j // j ∈ Finset.univ.erase k} → Diagram N :=
    fun o ↦ o.elim (P₂.obj (element s)) fun j ↦ P.obj (element (T.δ j.1 s))
  let f : ∀ o, Q o ⟶ P.obj (element s) := fun o ↦ match o with
    | none => φ.app (element s)
    | some j => P.map (face s j.1)
  let v : ∀ o, Q o ⟶ Z := fun o ↦ match o with
    | none => g
    | some j => ψ j
  have hmixed : ∀ (j : {j // j ∈ Finset.univ.erase k}) {K : (Fin N → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (x₀ : ((P₂.obj (element s)).obj K).obj l)
      (y : ((P.obj (element (T.δ j.1 s))).obj K).obj l),
      ((φ.app (element s)).app K).app l x₀ = ((P.map (face s j.1)).app K).app l y →
        (g.app K).app l x₀ = ((ψ j).app K).app l y := by
    intro j K l x₀ y e
    have hy : ∃ z, ((P₂.map (face s j.1)).app K).app l z = x₀ := by
      rcases h.mem_face n s j.1 x₀ ⟨y, e.symm⟩ with ⟨a, ha⟩ | hy
      · subst ha
        have ea : ((α.app (element s)).app K).app l a = ((P.map (face s j.1)).app K).app l y :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (h.comp (element s)) K) l) a).symm.trans e
        obtain ⟨a', rfl⟩ := h'.mem_range n s j.1 y ⟨a, ea⟩
        obtain rfl : a = ((G.map (δ j.1)).app K).app l a' :=
          @injective_app_of_mono _ _ _ _ (h'.mono _) K l _ _ (ea.trans (face_app_part s j.1 a'))
        exact ⟨_, face_app_part (α := α₂) s j.1 a'⟩
      · exact hy
    obtain ⟨z, rfl⟩ := hy
    have := h'.mono_δ n s j.1
    obtain rfl : ((φ.app (element (T.δ j.1 s))).app K).app l z = y :=
      injective_app_of_mono (P.map (face s j.1)) K l
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          (φ.naturality (face s j.1)) K) l) z).symm.trans e)
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (hpart j) K) l) z).symm
  have hface : ∀ (i j : {j // j ∈ Finset.univ.erase k}) {K : (Fin N → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (y : ((P.obj (element (T.δ i.1 s))).obj K).obj l)
      (y' : ((P.obj (element (T.δ j.1 s))).obj K).obj l),
      ((P.map (face s i.1)).app K).app l y = ((P.map (face s j.1)).app K).app l y' →
        ((ψ i).app K).app l y = ((ψ j).app K).app l y' := by
    intro i j K l y y' e
    by_cases hij : i = j
    · subst hij
      have := h'.mono_δ n s i.1
      rw [injective_app_of_mono _ K l e]
    have hi := Finset.ne_of_mem_erase i.2
    have hj := Finset.ne_of_mem_erase j.2
    have hij' : i.1 ≠ j.1 := fun e ↦ hij (Subtype.ext e)
    obtain _ | m := n
    · exact absurd hij' (by omega)
    exact h'.read_app_eq_of_meet s (hb _ hi) (hb _ hj) (fun a b ↦ map_app_horn_face u hi hj) hij' e
  obtain ⟨L, hL⟩ := exists_desc_images f (members φ s (Finset.univ.erase k))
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
  obtain ⟨M, hM⟩ := (h.isLocal_ι_members h₂ h' s
    ⟨k.succAbove 0, Finset.mem_erase.2 ⟨Fin.succAbove_ne k 0, Finset.mem_univ _⟩⟩
    fun e ↦ Finset.notMem_erase k _ (e ▸ Finset.mem_univ k)).exists_extension hZ L
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm ⟨s, M⟩, ?_, ?_⟩
  · refine SSet.horn.hom_ext _ _ fun j hj ↦ ?_
    symm
    refine OverSimplex.ext' ((T.map_id_apply _ _).symm.trans (hb j hj)) ?_
    refine ((hL (some ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩)).symm).trans ?_
    rw [← hM]
    rfl
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg ((singOverRestrict φ Z).app (op ⦋n + 1⦌))
      (Equiv.apply_symm_apply SSet.yonedaEquiv (⟨s, M⟩ : OverSimplex P Z (op ⦋n + 1⦌)))).trans ?_
    refine OverSimplex.ext' rfl ((OverSimplex.read_id _ _).trans ?_)
    refine Eq.trans ?_ (hL none)
    rw [← hM]
    rfl

end RestrictsOver

end TangleGeneral.Glued
