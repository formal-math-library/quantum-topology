import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.Labelled
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The pieces over a subset, with the action of the fundamental group

The path classes from the base point to a subset, up to paths in the subset, are the path
components of what lies over it in the universal cover. The fundamental group moves them, the
classes label the subset by them, and every labelling of the subset factors through this one.

## Main definitions

* `Canon.Piece`: the pieces over a subset.
* `Canon.Piece.labelling`: the universal labelling.
* `Canon.Piece.lift`: the map that a labelling induces on pieces.

## Main results

* `Canon.Piece.smul_mk_eq_iff`: the stabiliser of a piece is the image of the fundamental group
  of the subset.
-/

noncomputable section

open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {W : Set M}

/-- Two classes over a subset are related when a path in the subset leads from one to the
other. -/
def pieceSetoid (x₀ : M) (W : Set M) : Setoid (Σ x : W, Quotient x₀ (x : M)) where
  r a b := ∃ η : Path a.1 b.1, b.2 = a.2.trans (mk (η.map continuous_subtype_val))
  iseqv :=
    { refl := fun a => ⟨Path.refl _, by
        rw [show (Path.refl a.1).map continuous_subtype_val = Path.refl (a.1 : M) from rfl,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]⟩
      symm := fun {a b} ⟨η, h⟩ => ⟨η.symm, by
        rw [show η.symm.map continuous_subtype_val = (η.map continuous_subtype_val).symm from
            Path.ext rfl, Path.Homotopic.Quotient.mk_symm, h,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]⟩
      trans := fun {a b c} ⟨η, h⟩ ⟨ζ, h'⟩ => ⟨η.trans ζ, by
        rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, h', h,
          Path.Homotopic.Quotient.trans_assoc]⟩ }

/-- The pieces over `W`: path classes from the base point to `W`, up to paths in `W`. -/
def Piece (x₀ : M) (W : Set M) : Type _ := _root_.Quotient (pieceSetoid x₀ W)

namespace Piece

/-- The piece of a path class that ends in `W`. -/
def of {x : M} (hx : x ∈ W) (p : Quotient x₀ x) : Piece x₀ W :=
  _root_.Quotient.mk _ ⟨⟨x, hx⟩, p⟩

theorem exists_of (v : Piece x₀ W) :
    ∃ (x : M) (hx : x ∈ W) (p : Quotient x₀ x), of hx p = v := by
  obtain ⟨⟨⟨x, hx⟩, p⟩, rfl⟩ := _root_.Quotient.exists_rep v
  exact ⟨x, hx, p, rfl⟩

theorem of_eq_of_iff {x y : M} {hx : x ∈ W} {hy : y ∈ W} {p : Quotient x₀ x}
    {q : Quotient x₀ y} : of hx p = of hy q ↔
      ∃ η : Path x y, (∀ t, η t ∈ W) ∧ q = p.trans (mk η) := by
  refine _root_.Quotient.eq.trans ⟨?_, ?_⟩
  · rintro ⟨η, h⟩
    exact ⟨η.map continuous_subtype_val, fun t => (η t).2, h⟩
  · rintro ⟨η, hη, h⟩
    exact ⟨⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩, h⟩

theorem of_trans {x y : M} (hx : x ∈ W) (hy : y ∈ W) (p : Quotient x₀ x) (η : Path x y)
    (hη : ∀ t, η t ∈ W) : of hy (p.trans (mk η)) = of hx p :=
  (of_eq_of_iff.2 ⟨η, hη, rfl⟩).symm

theorem of_cast {x y z : M} (e : x = y) (hx : x ∈ W) (hy : y ∈ W) (q : Quotient z y) :
    of hx (q.cast rfl e) = of hy q := by
  subst e
  simp

instance : MulAction (FundamentalGroup M x₀) (Piece x₀ W) where
  smul g := _root_.Quotient.map (fun a => ⟨a.1, g⁻¹.toPath.trans a.2⟩)
    fun a b ⟨η, h⟩ => ⟨η, by rw [h, Path.Homotopic.Quotient.trans_assoc]⟩
  one_smul v := by
    obtain ⟨⟨x, p⟩, rfl⟩ := _root_.Quotient.exists_rep v
    refine congrArg (_root_.Quotient.mk _) (congrArg (Sigma.mk x) ?_)
    show ((1 : FundamentalGroup M x₀)⁻¹).toPath.trans p = p
    rw [inv_one]
    exact Path.Homotopic.Quotient.refl_trans p
  mul_smul g h v := by
    obtain ⟨⟨x, p⟩, rfl⟩ := _root_.Quotient.exists_rep v
    refine congrArg (_root_.Quotient.mk _) (congrArg (Sigma.mk x) ?_)
    show (g * h)⁻¹.toPath.trans p = g⁻¹.toPath.trans (h⁻¹.toPath.trans p)
    rw [mul_inv_rev, ← Path.Homotopic.Quotient.trans_assoc]
    rfl

theorem smul_of (g : FundamentalGroup M x₀) {x : M} (hx : x ∈ W) (p : Quotient x₀ x) :
    g • of hx p = of hx (g⁻¹.toPath.trans p) :=
  rfl

variable (x₀ W) in
/-- The universal labelling of `W`, by its pieces. -/
def labelling :
    Labelling (fun (g : FundamentalGroup M x₀) (v : Piece x₀ W) => g • v) W where
  toFun _ hx p := of hx p
  map_loop _ hx g p := by rw [smul_of, inv_inv]
  map_path _ _ hx hy p η hη := of_trans hx hy p η hη

/-- A labelling of `W` gives each piece a label. -/
def lift {V : Type*} {act : FundamentalGroup M x₀ → V → V} (L : Labelling act W) :
    Piece x₀ W → V :=
  _root_.Quotient.lift (fun a => L.toFun a.1 a.1.2 a.2) fun a b ⟨η, h⟩ => by
    rw [h]
    exact (L.map_path _ _ _ _ _ _ fun t => (η t).2).symm

@[simp] theorem lift_of {V : Type*} {act : FundamentalGroup M x₀ → V → V} (L : Labelling act W)
    {x : M} (hx : x ∈ W) (p : Quotient x₀ x) : lift L (of hx p) = L.toFun x hx p :=
  rfl

/-- The map that a labelling induces on pieces commutes with loops. -/
theorem lift_smul {V : Type*} [MulAction (FundamentalGroup M x₀) V]
    (L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) W)
    (g : FundamentalGroup M x₀) (P : Piece x₀ W) : lift L (g • P) = g • lift L P := by
  obtain ⟨x, hx, p, rfl⟩ := P.exists_of
  rw [smul_of, lift_of, lift_of, L.map_loop, inv_inv]

/-- A group element fixes a piece exactly when it is the class of a loop in `W`. -/
theorem smul_mk_eq_iff (g : FundamentalGroup M x₀) {x : M} (hx : x ∈ W) (γ : Path x₀ x) :
    g • of hx (mk γ) = of hx (mk γ) ↔
      g ∈ CharacterVariety.pi1Image W ⟨x, hx⟩ γ := by
  refine ⟨fun h => ?_, fun h => (labelling x₀ W).act_eq_of_mem_pi1Image hx subset_rfl hx γ h⟩
  rw [smul_of, of_eq_of_iff] at h
  obtain ⟨η, hη, h⟩ := h
  let l : Path (⟨x, hx⟩ : W) ⟨x, hx⟩ :=
    ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  refine ⟨FundamentalGroup.fromPath (mk l), ?_⟩
  show FundamentalGroup.fromPath ((mk γ).trans ((mk η).trans (mk γ).symm)) = g
  have e : (Path.Homotopic.Quotient.symm g.toPath).trans ((mk γ).trans ((mk η).trans
      (mk γ).symm)) = Path.Homotopic.Quotient.refl x₀ := by
    rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc]
    conv_rhs => rw [← Path.Homotopic.Quotient.trans_symm (mk γ)]; arg 1; rw [h]
    rfl
  have e' := congrArg g.toPath.trans e
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl] at e'
  exact congrArg FundamentalGroup.fromPath e'

end Piece

end Canon

end
