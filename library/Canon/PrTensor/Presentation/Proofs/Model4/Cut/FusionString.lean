import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionHom
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.SubGrid

/-!
# The diagram of strings of grids of braided fusion categories

The strings of grids all of whose grids are fusion and all of whose edges preserve compact objects
form a property of the diagram of strings of Morita grids.  In characteristic zero it is local in
both directions of the grids, so that it cuts out a diagram with gluings, tuples and lifts.

## Main definitions

* `BraidedDualizability.BrTensModel.GridCondition.IsFusionString`,
  `GridCondition.fusionProperty`.

## Main results

* `GridCondition.isGridLocal_fusionProperty`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon TensModel

variable {k : Type u} [Field k] {C : GridCondition k} {m m' : ℕ} {P Q P' Q' R R' : Type}
  [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q'] [Preorder R] [Preorder R']

namespace GridCondition

/-- A string of grids of braided fusion categories: its grids are fusion and its edges preserve
compact objects. -/
structure IsFusionString (z : C.StringCat m P Q R) : Prop where
  /-- The grids are fusion. -/
  vertex : ∀ β, (z.1 β).1.IsFusion
  /-- The edges preserve compact objects. -/
  edge : ∀ {β γ : R} (h : β ≤ γ), (z.2.map h).IsCompact

/-- Restrictions of fusion strings are fusion. -/
theorem IsFusionString.restrict {z : C.StringCat m P Q R} (hz : IsFusionString z)
    (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (r : R' →o R) :
    IsFusionString ((restrictStrings (C := C) φ f e r).obj z) where
  vertex β := (hz.vertex (r β)).pullback φ f e
  edge h := (hz.edge (r.monotone h)).pullback φ f e

variable (C) in
/-- The property of being a string of grids of braided fusion categories. -/
def fusionProperty : DiagramProperty C.stringDiagram where
  holds _ z := IsFusionString z
  map _ _ hz := hz.restrict _ _ _ _

/-- A property of morphisms of grids that passes along invertible icons passes along
isomorphisms of strings, edge by edge. -/
theorem map_of_iso (T : ∀ {L L' : GridData k m P Q}, GridHom L L' → Prop)
    (hT : ∀ {L L' : GridData k m P Q} {F G : GridHom L L'}, (F ≅ G) → T F → T G)
    {z z' : C.StringCat m P Q R} (e : z ≅ z') {β γ : R} (h : β ≤ γ) (hz : T (z.2.map h)) :
    T (z'.2.map h) := by
  obtain ⟨V, x⟩ := z
  obtain ⟨V', y⟩ := z'
  obtain ⟨⟨η⟩, inv, h₁, h₂⟩ := e
  rename_i y
  let e' : x ≅ y := (C.stringIncl V).preimageIso ⟨⟨η⟩, inv, h₁, h₂⟩
  exact hT ⟨e'.hom.app h, e'.inv.app h, congrArg (fun t : x ⟶ x ↦ t.app h) e'.hom_inv_id,
    congrArg (fun t : y ⟶ y ↦ t.app h) e'.inv_hom_id⟩ hz

/-- Fusion strings are closed under isomorphisms. -/
theorem IsFusionString.of_iso {z z' : C.StringCat m P Q R} (e : z ≅ z') (hz : IsFusionString z) :
    IsFusionString z' := by
  obtain ⟨V, x⟩ := z
  obtain ⟨V', y⟩ := z'
  obtain ⟨⟨η⟩, inv, h₁, h₂⟩ := e
  rename_i y
  let e' : x ≅ y := (C.stringIncl V).preimageIso ⟨⟨η⟩, inv, h₁, h₂⟩
  exact ⟨hz.vertex, fun h ↦ map_of_iso (C := C) GridHom.IsCompact (fun e ↦ .of_iso e)
    ((C.stringIncl V).mapIso e') h (hz.edge h)⟩

/-- Isomorphic strings have equal grids. -/
theorem fst_eq_of_iso {z z' : C.StringCat m P Q R} (e : z ≅ z') (β : R) :
    z.1 β = z'.1 β := by
  obtain ⟨V, x⟩ := z
  obtain ⟨V', y⟩ := z'
  obtain ⟨⟨η⟩, _, _, _⟩ := e
  rfl

/-- An edge between equal points is an equivalence on every box. -/
theorem isBoxwiseEquivalence_map_self (z : C.StringCat m P Q R) {β γ : R} (h : β ≤ γ)
    (e : β = γ) : (z.2.map h).IsBoxwiseEquivalence := by
  subst e
  exact GridHom.isBoxwiseEquivalence_id.of_iso (z.2.idIso β)

/-- A string of length two whose long edge is degenerate has that edge an equivalence on every
box. -/
theorem isBoxwiseEquivalence_long {s : C.StringCat m P Q (Fin 3)} {y : C.StringCat m P Q (Fin 1)}
    (e : (restrictVertices (C := C) (SimplexCategory.δ (1 : Fin 3)).toOrderHom).obj s ≅
      (restrictVertices (C := C) (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj y) :
    (s.2.map (show (0 : Fin 3) ≤ 2 by decide)).IsBoxwiseEquivalence :=
  map_of_iso GridHom.IsBoxwiseEquivalence (fun e ↦ .of_iso e) e.symm
    (show (0 : Fin 2) ≤ 1 by decide)
    (isBoxwiseEquivalence_map_self y _ (Subsingleton.elim _ _))

/-- Restriction in the column of the diagram only restricts the vertices. -/
theorem restrict_column {γ : SegalGamma} {a q : SimplexCategoryᵒᵖ} {b b' : SimplexCategory}
    (g : b' ⟶ b)
    (z : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin (b.len + 1))) :
    ((Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q) g).obj z :
        C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin (b'.len + 1))) =
      (restrictVertices (C := C) g.toOrderHom).obj z :=
  Functor.congr_obj (C.map_lengths γ a q g) z

/-- In a triangle whose long edge is degenerate up to isomorphism that edge is an equivalence on
every box. -/
theorem isBoxwiseEquivalence_triangle {γ : SegalGamma} {a q : SimplexCategoryᵒᵖ}
    {s : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 3)}
    {z : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 1)}
    (e : Nonempty ((Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.δ (1 : Fin 3))).obj s ≅
      (Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.σ (0 : Fin 1))).obj z)) :
    ((s.2.map (show (0 : Fin 3) ≤ 1 by decide)).comp
      (s.2.map (show (1 : Fin 3) ≤ 2 by decide))).IsBoxwiseEquivalence :=
  (isBoxwiseEquivalence_long
    (eqToIso (restrict_column (SimplexCategory.δ (1 : Fin 3)) s).symm ≪≫ e.some ≪≫
      eqToIso (restrict_column (SimplexCategory.σ (0 : Fin 1)) z))).of_iso
    (s.2.compIso _ _).symm

/-- An edge that is invertible up to isomorphism is an equivalence on every box. -/
theorem isBoxwiseEquivalence_of_invertible {γ : SegalGamma} {a q : SimplexCategoryᵒᵖ}
    {f : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 2)}
    (hf : Universe.IsInvertibleString (GridDiagram.column C.stringDiagram γ a q) f)
    {β δ : Fin 2} (h : β ≤ δ) : (f.2.map h).IsBoxwiseEquivalence := by
  by_cases e : β = δ
  · exact isBoxwiseEquivalence_map_self f h e
  obtain ⟨rfl, rfl⟩ : β = 0 ∧ δ = 1 := by omega
  obtain ⟨⟨s, z, ⟨e₂⟩, e₁⟩, t, z', ⟨e₀⟩, e₁'⟩ := hf
  let i₂ : (restrictVertices (C := C) (SimplexCategory.δ (2 : Fin 3)).toOrderHom).obj s ≅ f :=
    eqToIso (restrict_column (SimplexCategory.δ (2 : Fin 3)) s).symm ≪≫ e₂
  let i₀ : (restrictVertices (C := C) (SimplexCategory.δ (0 : Fin 3)).toOrderHom).obj t ≅ f :=
    eqToIso (restrict_column (SimplexCategory.δ (0 : Fin 3)) t).symm ≪≫ e₀
  exact GridHom.isBoxwiseEquivalence_of_split
    (map_of_iso GridHom.IsSplitRight (fun e ↦ .of_iso e) i₂ h
      (GridHom.isSplitRight_of_comp (isBoxwiseEquivalence_triangle e₁)))
    (map_of_iso GridHom.IsSplitLeft (fun e ↦ .of_iso e) i₀ h
      (GridHom.isSplitLeft_of_comp (isBoxwiseEquivalence_triangle e₁')))

section Column

variable {γ : SegalGamma} {a q : SimplexCategoryᵒᵖ}

/-- An edge that is invertible up to isomorphism is a fusion string when its source is fusion. -/
theorem isFusionString_of_invertible
    {f : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 2)}
    (hf : Universe.IsInvertibleString (GridDiagram.column C.stringDiagram γ a q) f)
    (h : IsFusionString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplexCategory.δ (1 : Fin 2))).obj f)) :
    IsFusionString f := by
  have h' := (restrict_column (SimplexCategory.δ (1 : Fin 2)) f) ▸ h
  have h₀ : (f.1 0).1.IsFusion := h'.vertex 0
  refine ⟨fun β ↦ ?_, fun e ↦ (isBoxwiseEquivalence_of_invertible hf e).isCompact⟩
  obtain rfl | rfl : β = 0 ∨ β = 1 := by omega
  exacts [h₀, (isBoxwiseEquivalence_of_invertible hf (Fin.zero_le 1)).isFusion h₀]

variable {s : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 3)}
  {z : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 1)}

/-- A triangle with fusion grids and both short edges equivalences on every box is a fusion
string, and a point it degenerates to is one. -/
theorem isFusionString_triangle (hv : ∀ β, (s.1 β).1.IsFusion)
    (h₀₁ : (s.2.map (show (0 : Fin 3) ≤ 1 by decide)).IsBoxwiseEquivalence)
    (h₁₂ : (s.2.map (show (1 : Fin 3) ≤ 2 by decide)).IsBoxwiseEquivalence)
    (e : Nonempty ((Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.δ (1 : Fin 3))).obj s ≅
      (Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.σ (0 : Fin 1))).obj z)) :
    IsFusionString s ∧ IsFusionString z := by
  let i := eqToIso (restrict_column (SimplexCategory.δ (1 : Fin 3)) s).symm ≪≫ e.some ≪≫
    eqToIso (restrict_column (SimplexCategory.σ (0 : Fin 1)) z)
  have hs : IsFusionString s := by
    refine ⟨hv, fun {β δ} h ↦ ?_⟩
    by_cases hβ : β = δ
    · exact (isBoxwiseEquivalence_map_self s h hβ).isCompact
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        β = 0 ∧ δ = 1 ∨ β = 1 ∧ δ = 2 ∨ β = 0 ∧ δ = 2 := by omega
    exacts [h₀₁.isCompact, h₁₂.isCompact, (isBoxwiseEquivalence_long i).isCompact]
  refine ⟨hs, fun β ↦ ?_, fun {β δ} h ↦
    (isBoxwiseEquivalence_map_self z h (Subsingleton.elim _ _)).isCompact⟩
  have hσ : IsFusionString
      ((restrictVertices (C := C) (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj z) :=
    .of_iso i ⟨fun β ↦ hs.vertex _, fun h ↦ hs.edge _⟩
  exact (Subsingleton.elim (0 : Fin 1) β) ▸ hσ.vertex 0

/-- A triangle whose first edge is invertible and fusion, with degenerate long edge, is fusion. -/
theorem isFusionString_triangle_fst
    (e : Nonempty ((Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.δ (1 : Fin 3))).obj s ≅
      (Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.σ (0 : Fin 1))).obj z))
    (hf : Universe.IsInvertibleString (GridDiagram.column C.stringDiagram γ a q)
      ((Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.δ (2 : Fin 3))).obj s))
    (h : IsFusionString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplexCategory.δ (2 : Fin 3))).obj s)) :
    IsFusionString s ∧ IsFusionString z := by
  have h' := restrict_column (SimplexCategory.δ (2 : Fin 3)) s ▸ h
  have h₀₁ : (s.2.map (show (0 : Fin 3) ≤ 1 by decide)).IsBoxwiseEquivalence :=
    map_of_iso GridHom.IsBoxwiseEquivalence (fun e ↦ .of_iso e)
      (eqToIso (restrict_column (SimplexCategory.δ (2 : Fin 3)) s)) (Fin.zero_le 1)
      (isBoxwiseEquivalence_of_invertible hf (Fin.zero_le 1))
  have h₁₂ := h₀₁.of_comp (isBoxwiseEquivalence_triangle e)
  refine isFusionString_triangle (fun β ↦ ?_) h₀₁ h₁₂ e
  obtain rfl | rfl | rfl : β = 0 ∨ β = 1 ∨ β = 2 := by omega
  exacts [h'.vertex 0, h'.vertex 1, h₁₂.isFusion (h'.vertex 1)]

/-- A triangle whose second edge is invertible and fusion, with degenerate long edge, is fusion. -/
theorem isFusionString_triangle_snd
    (e : Nonempty ((Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.δ (1 : Fin 3))).obj s ≅
      (Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.σ (0 : Fin 1))).obj z))
    (hf : Universe.IsInvertibleString (GridDiagram.column C.stringDiagram γ a q)
      ((Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
        (SimplexCategory.δ (0 : Fin 3))).obj s))
    (h : IsFusionString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplexCategory.δ (0 : Fin 3))).obj s)) :
    IsFusionString s ∧ IsFusionString z := by
  have h' := restrict_column (SimplexCategory.δ (0 : Fin 3)) s ▸ h
  have h₁₂ : (s.2.map (show (1 : Fin 3) ≤ 2 by decide)).IsBoxwiseEquivalence :=
    map_of_iso GridHom.IsBoxwiseEquivalence (fun e ↦ .of_iso e)
      (eqToIso (restrict_column (SimplexCategory.δ (0 : Fin 3)) s)) (Fin.zero_le 1)
      (isBoxwiseEquivalence_of_invertible hf (Fin.zero_le 1))
  have h₀₁ := h₁₂.of_comp_right (isBoxwiseEquivalence_triangle e)
  have h₂ : (s.1 2).1.IsFusion := h'.vertex 1
  have ends : s.1 0 = s.1 2 := by
    obtain ⟨i⟩ := e
    exact (fst_eq_of_iso (eqToIso (restrict_column _ s).symm ≪≫ i ≪≫
      eqToIso (restrict_column _ z)) 0).trans
        (fst_eq_of_iso (eqToIso (restrict_column _ s).symm ≪≫ i ≪≫
          eqToIso (restrict_column _ z)) 1).symm
  refine isFusionString_triangle (fun β ↦ ?_) h₀₁ h₁₂ e
  obtain rfl | rfl | rfl : β = 0 ∨ β = 1 ∨ β = 2 := by omega
  exacts [ends ▸ h₂, h'.vertex 0, h₂]

/-- A string is fusion when its front and its last edge are. -/
theorem isFusionString_of_string {n : ℕ}
    {z : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin (n + 1 + 1))}
    (h : IsFusionString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplicialSpace.frontIncl n 1)).obj z))
    (h' : IsFusionString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplicialSpace.backIncl n 1)).obj z)) :
    IsFusionString z := by
  have hf := restrict_column (SimplicialSpace.frontIncl n 1) z ▸ h
  have hb := restrict_column (SimplicialSpace.backIncl n 1) z ▸ h'
  refine ⟨fun β ↦ ?_, fun {β δ} e ↦ ?_⟩
  · by_cases hβ : β.val ≤ n
    · exact hf.vertex (⟨β.val, Nat.lt_succ_of_le hβ⟩ : Fin (n + 1))
    · have : β = (SimplicialSpace.backIncl n 1).toOrderHom 1 := Fin.ext (by
        have := β.isLt
        change β.val = n + 1
        omega)
      exact this ▸ hb.vertex 1
  · by_cases hδ : δ.val ≤ n
    · exact hf.edge (β := (⟨β.val, by omega⟩ : Fin (n + 1)))
        (γ := (⟨δ.val, by omega⟩ : Fin (n + 1))) e
    have hδ' : δ = (SimplicialSpace.backIncl n 1).toOrderHom 1 := Fin.ext (by
      have := δ.isLt
      change δ.val = n + 1
      omega)
    subst hδ'
    by_cases hβ : β.val ≤ n
    · let mid : Fin (n + 1 + 1) := (SimplicialSpace.backIncl n 1).toOrderHom 0
      exact ((hf.edge (β := (⟨β.val, by omega⟩ : Fin (n + 1))) (γ := Fin.last n) hβ).comp
        (hb.edge (β := 0) (γ := 1) (Fin.zero_le 1))).of_iso
          (z.2.compIso (γ := mid) hβ ((SimplicialSpace.backIncl n 1).toOrderHom.monotone
            (Fin.zero_le 1)))
    · exact (isBoxwiseEquivalence_map_self z e (Fin.ext (by
        have := β.isLt
        change β.val = n + 1
        omega))).isCompact

end Column

section Local

variable [CharZero k] (hC : ∀ {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L : GridData k m P Q}, C.holds L → L.IsMorita)

include hC

/-- A string of Morita grids is fusion when its restrictions along a cover of the first preorder
are. -/
theorem isFusionString_of_cover {P₁ P₂ : Type} [Preorder P₁] [Preorder P₂]
    {z : C.StringCat m P Q R} {φ : ColourMap m m} (hφ : ∀ S, φ.toFun S = S) {f₁ : P₁ →o P}
    {f₂ : P₂ →o P} (hf : IsCover f₁ f₂)
    (h₁ : IsFusionString ((restrictStrings (C := C) φ f₁ OrderHom.id OrderHom.id).obj z))
    (h₂ : IsFusionString ((restrictStrings (C := C) φ f₂ OrderHom.id OrderHom.id).obj z)) :
    IsFusionString z := by
  have v : ∀ β, (z.1 β).1.IsFusion := fun β S ↦ by
    have a : ((z.1 β).1.plane (φ.toFun S)).IsFusion :=
      .of_cover ((hC (z.1 β).2).plane _) hf (h₁.vertex β S) (h₂.vertex β S)
    rwa [hφ S] at a
  refine ⟨v, fun {β δ} h S ↦ ?_⟩
  have a : ((z.2.map h).hom (φ.toFun S)).IsCompact :=
    .of_cover ((hC (z.1 β).2).plane _) ((hC (z.1 δ).2).plane _) (v β _) (v δ _) hf
      (fun i j hij p q g ↦ h₁.edge h S i j hij p q g) fun i j hij p q g ↦
        h₂.edge h S i j hij p q g
  rwa [hφ S] at a

/-- A string of Morita grids is fusion when its restrictions along a cover of the second preorder
are. -/
theorem isFusionString_of_cover_snd {Q₁ Q₂ : Type} [Preorder Q₁] [Preorder Q₂]
    {z : C.StringCat m P Q R} {φ : ColourMap m m} (hφ : ∀ S, φ.toFun S = S) {f₁ : Q₁ →o Q}
    {f₂ : Q₂ →o Q} (hf : IsCover f₁ f₂)
    (h₁ : IsFusionString ((restrictStrings (C := C) φ OrderHom.id f₁ OrderHom.id).obj z))
    (h₂ : IsFusionString ((restrictStrings (C := C) φ OrderHom.id f₂ OrderHom.id).obj z)) :
    IsFusionString z := by
  have v : ∀ β, (z.1 β).1.IsFusion := fun β S ↦ by
    have a : ((z.1 β).1.plane (φ.toFun S)).IsFusion :=
      .of_cover_snd ((hC (z.1 β).2).plane _) hf (h₁.vertex β S) (h₂.vertex β S)
    rwa [hφ S] at a
  refine ⟨v, fun {β δ} h S ↦ ?_⟩
  have a : ((z.2.map h).hom (φ.toFun S)).IsCompact :=
    .of_cover_snd ((hC (z.1 β).2).plane _) ((hC (z.1 δ).2).plane _) (v β _) (v δ _) hf
      (fun i j hij p q g ↦ h₁.edge h S i j hij p q g) fun i j hij p q g ↦
        h₂.edge h S i j hij p q g
  rwa [hφ S] at a

/-- A string over several points is fusion when it is at each point. -/
theorem isFusionString_of_points {z : C.StringCat m P Q R}
    (h : ∀ i : Fin m, IsFusionString ((restrictStrings (C := C) (colourMap (SegalGamma.proj m i))
      OrderHom.id OrderHom.id OrderHom.id).obj z)) : IsFusionString z := by
  let single : Fin m → Fin m → Bool := fun i ↦
    (colourMap (SegalGamma.proj m i)).toFun fun _ ↦ true
  have hs : IsSingleColour single := fun a x ↦ by
    by_cases e : x = a <;> simp [single, colourMap, SegalGamma.proj, e]
  have v : ∀ β, (z.1 β).1.IsFusion := fun β ↦
    .of_single (hC (z.1 β).2) hs fun i ↦
      (congrArg Plane.IsFusion (Plane.restrict_id _)).mp ((h i).vertex β fun _ ↦ true)
  have key : ∀ {A B A' B' : Plane k P Q} (F : PlaneHom A B) (G : PlaneHom A' B'),
      A = A' → B = B' → HEq F G → F.IsCompact → G.IsCompact := by
    intro A B A' B' F G e e' hFG hF
    subst e e'
    exact eq_of_heq hFG ▸ hF
  exact ⟨v, fun {β δ} hβ ↦ .of_single (hC (z.1 β).2) (hC (z.1 δ).2) (v β) (v δ) hs
    fun i ↦ key _ _ (Plane.restrict_id _) (Plane.restrict_id _) (PlaneHom.heq_restrict_id _)
      ((h i).edge hβ fun _ ↦ true)⟩

/-- With the second direction fixed the property is local. -/
theorem isLocal_atSecond (q : SimplexCategory) :
    DiagramProperty.IsLocal (P := GridDiagram.atSecond C.stringDiagram q)
      ((fusionProperty C).precomp (GridDiagram.secondIndex q)) where
  of_iso e h := IsFusionString.of_iso e h
  of_invertible γ a _ hf h := isFusionString_of_invertible (γ := γ) (a := a) (q := op q) hf h
  triangle_fst γ a _ _ e hf h :=
    isFusionString_triangle_fst (γ := γ) (a := a) (q := op q) e hf h
  triangle_snd γ a _ _ e hf h :=
    isFusionString_triangle_snd (γ := γ) (a := a) (q := op q) e hf h
  of_string γ a {_} _ h h' := isFusionString_of_string (γ := γ) (a := a) (q := op q) h h'
  of_glue {a _} _ _ h h' :=
    isFusionString_of_cover hC (fun _ ↦ rfl)
      (isCover_front_back (SimplicialSpace.frontIncl a 1).toOrderHom
        (SimplicialSpace.backIncl a 1).toOrderHom (fun _ ↦ rfl) rfl rfl) h h'
  of_tuple _ _ h := isFusionString_of_points hC h

/-- With the first direction fixed the property is local. -/
theorem isLocal_atFirst (a : SimplexCategory) :
    DiagramProperty.IsLocal (P := GridDiagram.atFirst C.stringDiagram a)
      ((fusionProperty C).precomp (GridDiagram.firstIndex a)) where
  of_iso e h := IsFusionString.of_iso e h
  of_invertible γ q _ hf h := isFusionString_of_invertible (γ := γ) (a := op a) (q := q) hf h
  triangle_fst γ q _ _ e hf h :=
    isFusionString_triangle_fst (γ := γ) (a := op a) (q := q) e hf h
  triangle_snd γ q _ _ e hf h :=
    isFusionString_triangle_snd (γ := γ) (a := op a) (q := q) e hf h
  of_string γ q {_} _ h h' := isFusionString_of_string (γ := γ) (a := op a) (q := q) h h'
  of_glue {p _} _ _ h h' :=
    isFusionString_of_cover_snd hC (fun _ ↦ rfl)
      (isCover_front_back (SimplicialSpace.frontIncl p 1).toOrderHom
        (SimplicialSpace.backIncl p 1).toOrderHom (fun _ ↦ rfl) rfl rfl) h h'
  of_tuple _ _ h := isFusionString_of_points hC h

/-- The fusion strings of Morita grids are local in both directions. -/
theorem isGridLocal_fusionProperty : (fusionProperty C).IsGridLocal :=
  ⟨isLocal_atSecond hC, isLocal_atFirst hC⟩

end Local

end GridCondition

end BraidedDualizability.BrTensModel
