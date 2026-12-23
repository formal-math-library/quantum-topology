import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringExtend
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringExtension

/-!
# Strings of grids with up to three vertices

Strings from one morphism of grids and from a composable pair with a composite, both with strict
identities and stable under restriction.

## Main definitions

* `BraidedDualizability.BrTensModel.GridString.single`: the string of length `0`.
* `BraidedDualizability.BrTensModel.GridString.ofHom`: the string of one morphism.
* `BraidedDualizability.BrTensModel.GridString.ofTriangle`: the string of a triangle.
-/

noncomputable section

open CategoryTheory
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m m' : ℕ} {P Q P' Q' R R' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] [Preorder R] [Preorder R']

namespace GridString

/-- The string of length `0`, with the identity as its edge. -/
def single {V : Fin 1 → GridData k m P Q} : GridString V where
  map {β γ} _ := Eq.rec (motive := fun γ _ ↦ GridHom (V β) (V γ)) (GridHom.id (V β))
    (Subsingleton.elim β γ)
  idIso _ := Iso.refl _
  compIso {β γ δ} _ _ := by
    obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β δ
    exact GridHom.idCompIso _
  assoc {β γ δ ε} _ _ _ _ _ _ _ _ _ _ _ := by
    obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β δ
    obtain rfl := Subsingleton.elim β ε
    rfl
  id_comp {β γ} _ _ _ _ _ _ _ _ _ := by
    obtain rfl := Subsingleton.elim β γ
    exact Category.comp_id _
  comp_id {β γ} _ _ _ _ _ _ _ _ _ := by
    obtain rfl := Subsingleton.elim β γ
    exact Category.comp_id _

/-- The constant string of length `0`. -/
theorem const_eq_single (L : GridData k m P Q) : const (R := Fin 1) L = single :=
  eq_of_heq_components (Fin.cases (Fin.cases (fun _ ↦ rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
    (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (Fin.cases (fun _ _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
      fun i ↦ i.elim0)

/-- Restrictions of a string of length `0` are of length `0`. -/
theorem single_pullback {V : Fin 1 → GridData k m P Q} (φ : ColourMap m' m) (f : P' →o P)
    (d : Q' →o Q) :
    (single (V := V)).pullback φ f d OrderHom.id = single := by
  obtain ⟨L, rfl⟩ : ∃ L, V = fun _ ↦ L := ⟨V 0, funext fun β ↦ by rw [Subsingleton.elim β 0]⟩
  exact ((congrArg (·.pullback φ f d OrderHom.id) (const_eq_single L).symm).trans
    (pullback_const L φ f d OrderHom.id)).trans (const_eq_single _)

/-- The first vertex of an extended string is a string of length `0`. -/
theorem cons_vertices_head {n : ℕ} {W : Fin (n + 2) → GridData k m P Q}
    {x : GridString fun β : Fin (n + 1) ↦ W β.succ}
    {G : ∀ β : Fin (n + 1), GridHom (W 0) (W β.succ)}
    {e : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G β).comp (x.map h) ≅ G γ}
    (he : IsExtension x G e) :
    (vertices (OrderHom.const (Fin 1) (0 : Fin (n + 2)))).obj (cons e he) = single :=
  eq_of_heq_components (Fin.cases (Fin.cases (fun _ ↦ rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
    (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (Fin.cases (fun _ _ ↦ HEq.rfl) fun i ↦ i.elim0)
      fun i ↦ i.elim0) fun i ↦ i.elim0)

section Extended

variable {n : ℕ} {W : Fin (n + 2) → GridData k m P Q}
  {x : GridString fun β : Fin (n + 1) ↦ W β.succ}
  {G : ∀ β : Fin (n + 1), GridHom (W 0) (W β.succ)}
  {e : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G β).comp (x.map h) ≅ G γ}

/-- A face keeping the first vertex of an extended string is the extended string of the faces. -/
theorem cons_vertices_succMap_heq {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1))
    (he : IsExtension x G e) {W' : Fin (n' + 2) → GridData k m P Q}
    (eW : ∀ β, W (succMap g β) = W' β) {x' : GridString fun β : Fin (n' + 1) ↦ W' β.succ}
    {G' : ∀ β : Fin (n' + 1), GridHom (W' 0) (W' β.succ)}
    {e' : ∀ {β γ : Fin (n' + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he' : IsExtension x' G' e'}
    (hx : HEq ((vertices g).obj x) x')
    (hG : ∀ β, HEq (G (g β)) (G' β))
    (w : ∀ β γ (h : β ≤ γ), HEq (e (g.monotone h)) (e' h)) :
    HEq ((vertices (succMap g)).obj (cons e he)) (cons e' he') :=
  (heq_of_eq (cons_vertices_succMap e g he)).trans (cons_heq _ eW hx hG w)

end Extended

/-- Restriction takes the right unit comparison to the right unit comparison. -/
theorem compIdIso_pullback {L L' : GridData k m P Q} (F : GridHom L L') (φ : ColourMap m' m)
    (f : P' →o P) (d : Q' →o Q) :
    HEq ((GridHom.pullbackFunctor φ f d).mapIso (GridHom.compIdIso F))
      (GridHom.compIdIso (F.pullback φ f d)) := by
  refine GridHom.iso_heq rfl rfl ?_ HEq.rfl ?_
  · exact heq_of_eq ((GridHom.ext_of_comparisons (G := (F.pullback φ f d).comp
        ((GridHom.id L').pullback φ f d)) rfl (fun _ _ _ _ _ _ _ _ _ ↦ HEq.rfl)
        fun _ _ _ _ _ _ _ ↦ HEq.rfl).trans
      (congrArg ((F.pullback φ f d).comp ·) (GridHom.id_pullback L' φ f d)))
  · intro S p q g i j h X X' hX
    cases eq_of_heq hX
    exact HEq.rfl

/-- The right unit comparison at an identity is the identity. -/
theorem compIdIso_id (L : GridData k m P Q) :
    GridHom.compIdIso (GridHom.id L) = GridHom.idCompIso (GridHom.id L) :=
  Iso.ext (GridHom.hom_ext_cell fun _ _ _ _ _ _ _ _ ↦ rfl)

section Hom

variable {W : Fin 2 → GridData k m P Q}

/-- The edge from the first vertex of a string of length `1`. -/
def homEdges (F : GridHom (W 0) (W 1)) : ∀ β : Fin 1, GridHom (W 0) (W β.succ)
  | ⟨0, _⟩ => F

/-- The comparison at the first vertex of a string of length `1`. -/
def homIso (F : GridHom (W 0) (W 1)) : ∀ β γ : Fin 1, ∀ h : β ≤ γ,
    (homEdges F β).comp ((single (V := fun β : Fin 1 ↦ W β.succ)).map h) ≅ homEdges F γ
  | ⟨0, _⟩, ⟨0, _⟩, _ => GridHom.compIdIso F

/-- The edge of one morphism satisfies the conditions of an extension. -/
theorem isExtension_homIso (F : GridHom (W 0) (W 1)) :
    IsExtension single (homEdges F) fun {β γ} h ↦ homIso F β γ h where
  comp_id β _ _ _ _ _ _ _ _ := by fin_cases β; exact Category.comp_id _
  assoc {β γ δ} _ _ _ _ _ _ _ _ _ _ := by fin_cases β, γ, δ; rfl

/-- The string of length `1` of a morphism. -/
def ofHom (F : GridHom (W 0) (W 1)) : GridString W :=
  cons _ (isExtension_homIso F)

/-- Morphisms of strings of length `1` from icons. -/
def ofHomMap {F F' : GridHom (W 0) (W 1)} (η : F ⟶ F') (hη : GridHom.IsIsoDiag η) :
    ofHom F ⟶ ofHom F' :=
  consHom (𝟙 single)
    (Fin.cases (motive := fun β ↦ homEdges F β ⟶ homEdges F' β) η fun i ↦ i.elim0)
    (fun {β γ} _ ↦ by
      fin_cases β
      fin_cases γ
      exact (GridHom.compIdIso_naturality η).symm)
    (Fin.cases hη fun i ↦ i.elim0)

/-- Equal morphisms give equal strings of length `1`. -/
theorem heq_ofHom {W' : Fin 2 → GridData k m P Q} (eW : W = W')
    {F : GridHom (W 0) (W 1)} {F' : GridHom (W' 0) (W' 1)} (h : HEq F F') :
    HEq (ofHom F) (ofHom F') := by
  subst eW
  rw [eq_of_heq h]

/-- Restriction in the first two variables commutes with strings of length `1`. -/
theorem ofHom_pullback (F : GridHom (W 0) (W 1)) (φ : ColourMap m' m) (f : P' →o P) (d : Q' →o Q) :
    (ofHom F).pullback φ f d OrderHom.id =
      ofHom (W := fun β ↦ (W β).pullback φ f d) (F.pullback φ f d) :=
  eq_of_heq (cons_pullback_eq (isExtension_homIso F) φ f d (fun _ ↦ rfl)
    (heq_of_eq (single_pullback φ f d)) (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (fun _ ↦ compIdIso_pullback F φ f d) fun i ↦ i.elim0) fun i ↦ i.elim0))

/-- The constant string of length `1` is that of the identity. -/
theorem const_eq_ofHom (L : GridData k m P Q) :
    const (R := Fin 2) L = ofHom (W := fun _ ↦ L) (GridHom.id L) :=
  (const_eq_cons L).trans
    (eq_of_heq (cons_heq _ (fun _ ↦ rfl) (heq_of_eq (const_eq_single L))
      (Fin.cases HEq.rfl fun i ↦ i.elim0)
      (Fin.cases (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm) fun i ↦ i.elim0)
        fun i ↦ i.elim0)))

end Hom

section Triangle

variable {W : Fin 3 → GridData k m P Q} {F : GridHom (W 0) (W 1)} {G : GridHom (W 1) (W 2)}
  {H : GridHom (W 0) (W 2)}

/-- The edges from the first vertex of a triangle. -/
def triangleEdges (F : GridHom (W 0) (W 1)) (H : GridHom (W 0) (W 2)) :
    ∀ β : Fin 2, GridHom (W 0) (W β.succ)
  | ⟨0, _⟩ => F
  | ⟨1, _⟩ => H

/-- The comparisons at the first vertex of a triangle. -/
def triangleIso (τ : F.comp G ≅ H) : ∀ β γ : Fin 2, ∀ h : β ≤ γ,
    (triangleEdges F H β).comp ((ofHom (W := fun β : Fin 2 ↦ W β.succ) G).map h) ≅
      triangleEdges F H γ
  | ⟨0, _⟩, ⟨0, _⟩, _ => GridHom.compIdIso F
  | ⟨0, _⟩, ⟨1, _⟩, _ => τ
  | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero 0)
  | ⟨1, _⟩, ⟨1, _⟩, _ => GridHom.compIdIso H

/-- The edges of a triangle satisfy the conditions of an extension. -/
theorem isExtension_triangleIso (τ : F.comp G ≅ H) :
    IsExtension (ofHom (W := fun β : Fin 2 ↦ W β.succ) G) (triangleEdges F H)
      fun {β γ} h ↦ triangleIso τ β γ h where
  comp_id β _ _ _ _ _ _ _ _ := by fin_cases β <;> exact Category.comp_id _
  assoc {β γ δ} h h' S p q g i j hij X := by
    fin_cases β <;> fin_cases γ <;> fin_cases δ <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans rfl
        | exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The string of length `2` of a pair of morphisms with a composite. -/
def ofTriangle (τ : F.comp G ≅ H) : GridString W :=
  cons _ (isExtension_triangleIso τ)

/-- Morphisms of strings of length `2` from three compatible icons. -/
def ofTriangleMap {F' : GridHom (W 0) (W 1)} {G' : GridHom (W 1) (W 2)}
    {H' : GridHom (W 0) (W 2)} {τ : F.comp G ≅ H} {τ' : F'.comp G' ≅ H'} (η : F ⟶ F')
    (θ : G ⟶ G') (ζ : H ⟶ H') (w : τ.hom ≫ ζ = GridHom.hcomp η θ ≫ τ'.hom)
    (hη : GridHom.IsIsoDiag η) (hθ : GridHom.IsIsoDiag θ) : ofTriangle τ ⟶ ofTriangle τ' :=
  have hζ : GridHom.IsIsoDiag ζ := by
    rw [← Iso.inv_hom_id_assoc τ ζ, w]
    exact (GridHom.isIsoDiag_of_isIso _).comp
      ((hη.hcomp hθ).comp (GridHom.isIsoDiag_of_isIso _))
  consHom (ofHomMap θ hθ)
    (Fin.cases (motive := fun β ↦ triangleEdges F H β ⟶ triangleEdges F' H' β) η
      (Fin.cases ζ fun i ↦ i.elim0))
    (fun {β γ} h ↦ by
      fin_cases β <;> fin_cases γ
      · exact (GridHom.compIdIso_naturality η).symm
      · exact w
      · exact absurd h (by decide)
      · exact (GridHom.compIdIso_naturality ζ).symm)
    (Fin.cases hη (Fin.cases hζ fun i ↦ i.elim0))

/-- Equal triangles give equal strings of length `2`. -/
theorem heq_ofTriangle {W' : Fin 3 → GridData k m P Q} (eW : W = W')
    {F' : GridHom (W' 0) (W' 1)} {G' : GridHom (W' 1) (W' 2)} {H' : GridHom (W' 0) (W' 2)}
    (hF : HEq F F') (hG : HEq G G') (hH : HEq H H') {τ : F.comp G ≅ H}
    {τ' : F'.comp G' ≅ H'} (hτ : HEq τ τ') : HEq (ofTriangle τ) (ofTriangle τ') := by
  subst eW
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq hH
  rw [eq_of_heq hτ]

/-- Restriction in the first two variables commutes with strings of length `2`. -/
theorem ofTriangle_pullback (τ : F.comp G ≅ H) (φ : ColourMap m' m) (f : P' →o P) (d : Q' →o Q)
    {τ' : (F.pullback φ f d).comp (G.pullback φ f d) ≅ H.pullback φ f d}
    (hτ : HEq ((GridHom.pullbackFunctor φ f d).mapIso τ) τ') :
    (ofTriangle τ).pullback φ f d OrderHom.id =
      ofTriangle (W := fun β ↦ (W β).pullback φ f d) τ' := by
  refine eq_of_heq (cons_pullback_eq (isExtension_triangleIso τ) φ f d (fun _ ↦ rfl) ?_ ?_ ?_)
  · exact heq_of_eq (ofHom_pullback (W := fun β : Fin 2 ↦ W β.succ) G φ f d)
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases
      (Fin.cases (fun _ ↦ compIdIso_pullback F φ f d)
        (Fin.cases (fun _ ↦ hτ) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ compIdIso_pullback H φ f d) fun i ↦ i.elim0)) fun i ↦ i.elim0)

/-- The constant string of length `2` is that of the identities. -/
theorem const_eq_ofTriangle (L : GridData k m P Q) :
    const (R := Fin 3) L =
      ofTriangle (W := fun _ ↦ L) (F := GridHom.id L) (G := GridHom.id L) (H := GridHom.id L)
        (GridHom.idCompIso (GridHom.id L)) :=
  (const_eq_cons L).trans
    (eq_of_heq (cons_heq _ (fun _ ↦ rfl) (heq_of_eq (const_eq_ofHom L))
      (Fin.cases HEq.rfl (Fin.cases HEq.rfl fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm)
          (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
        (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
          (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm) fun i ↦ i.elim0))
          fun i ↦ i.elim0))))

/-- The face of a string of length `2` opposite to its first vertex. -/
theorem ofTriangle_pullback_succ (τ : F.comp G ≅ H) :
    (vertices (Fin.succOrderEmb 2).toOrderHom).obj (ofTriangle τ) =
      ofHom (W := fun β : Fin 2 ↦ W β.succ) G :=
  cons_pullback_succ _ (isExtension_triangleIso τ)

/-- The face of a string of length `2` opposite to its last vertex. -/
theorem ofTriangle_pullback_front (τ : F.comp G ≅ H) :
    HEq ((vertices (succMap (OrderHom.const (Fin 1) (0 : Fin 2)))).obj (ofTriangle τ))
      (ofHom (W := fun β ↦ W (succMap (OrderHom.const (Fin 1) (0 : Fin 2)) β)) F) := by
  refine cons_vertices_succMap_heq _ (isExtension_triangleIso τ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact heq_of_eq (cons_vertices_head
      (isExtension_homIso (W := fun β : Fin 2 ↦ W β.succ) G))
  · exact Fin.cases HEq.rfl fun i ↦ i.elim0
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0

/-- The face of a string of length `2` opposite to its middle vertex. -/
theorem ofTriangle_pullback_middle (τ : F.comp G ≅ H) :
    HEq ((vertices (succMap (Fin.succOrderEmb 1).toOrderHom)).obj (ofTriangle τ))
      (ofHom (W := fun β ↦ W (succMap (Fin.succOrderEmb 1).toOrderHom β)) H) := by
  refine cons_vertices_succMap_heq _ (isExtension_triangleIso τ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact heq_of_eq (cons_pullback_succ _
      (isExtension_homIso (W := fun β : Fin 2 ↦ W β.succ) G))
  · exact Fin.cases HEq.rfl fun i ↦ i.elim0
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0

end Triangle

end GridString

end BraidedDualizability.BrTensModel
