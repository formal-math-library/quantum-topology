/-
Tests for decorations of a homomorphism.
-/
import Canon.Published3.Bloch.Decoration
import Canon.Ptolemy.Decoration
import Mathlib.Algebra.Module.PUnit

/-!
# Tests for decorations of a homomorphism

* A decoration exists exactly when the stabilisers of the elements go into conjugates of the
  subgroup; an example has none.
* For a gluing of tetrahedra the decorations at the vertices of the lifted triangulation are the
  decorated representations.
* A decoration is determined by its values at one element of each orbit, and moves with the
  conjugation of the homomorphism.
-/

noncomputable section

open MulAction

namespace Published3.DecorationSanity

variable {π G V : Type*} [Group π] [Group G] [MulAction π V] (ρ : π →* G) (H : Subgroup G)

/-- A decoration exists exactly when the stabiliser of every element goes into a conjugate of `H`.
-/
theorem nonempty_decoration_iff : Nonempty (Decoration ρ H V) ↔
    ∀ e : V, ∃ g : G, ∀ α ∈ stabilizer π e, g⁻¹ * ρ α * g ∈ H := by
  constructor
  · rintro ⟨d⟩ e
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (d e)
    refine ⟨g, fun α hα => ?_⟩
    have h : d (α • e) = ρ α • d e := map_smulₛₗ d α e
    rw [mem_stabilizer_iff.1 hα, ← hg] at h
    rw [mul_assoc]
    exact QuotientGroup.eq.1 h
  · intro h
    choose g hg using h
    let r : V → V := fun e => Quotient.out (Quotient.mk (orbitRel π V) e)
    have hr : ∀ e, ∃ α : π, α • r e = e := fun e =>
      (orbitRel π V).symm' (Quotient.mk_out (s := orbitRel π V) e)
    choose a ha using hr
    refine ⟨⟨fun e => ((ρ (a e) * g (r e) : G) : G ⧸ H), fun β e => ?_⟩⟩
    have e1 : r (β • e) = r e := congrArg Quotient.out (Quotient.sound (s := orbitRel π V) ⟨β, rfl⟩)
    have h1 := ha (β • e)
    rw [e1] at h1 ⊢
    refine QuotientGroup.eq.2 ?_
    have h2 := hg _ ((a (β • e))⁻¹ * (β * a e)) (by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, ha e, inv_smul_eq_iff, h1])
    rw [map_mul, map_mul, map_inv] at h2
    convert h2 using 1
    simp only [smul_eq_mul]
    group

/-- The identity of the group with two elements has no decoration by elements at a fixed point. -/
theorem isEmpty_decoration :
    IsEmpty (Decoration (MonoidHom.id (Multiplicative (ZMod 2))) ⊥ PUnit) := by
  rw [← not_nonempty_iff, nonempty_decoration_iff]
  intro h
  obtain ⟨g, hg⟩ := h PUnit.unit
  have := hg (Multiplicative.ofAdd 1) (mem_stabilizer_iff.2 rfl)
  rw [Subgroup.mem_bot, MonoidHom.id_apply, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at this
  exact absurd this (by decide)

/-- Its values at one element of each orbit determine a decoration. -/
theorem eq_of_forall_orbit (d d' : Decoration ρ H V) (S : Set V)
    (hS : ∀ e, ∃ s ∈ S, ∃ α : π, α • s = e) (h : ∀ s ∈ S, d s = d' s) : d = d' := by
  ext e
  obtain ⟨s, hs, α, rfl⟩ := hS e
  rw [map_smulₛₗ, map_smulₛₗ, h s hs]

/-- The cosets `a g H` decorate the conjugate homomorphism `a ρ a⁻¹`. -/
theorem exists_conj (d : Decoration ρ H V) (a : G) :
    ∃ d' : Decoration ((MulAut.conj a).toMonoidHom.comp ρ) H V, ∀ e, d' e = a • d e := by
  refine ⟨⟨fun e => a • d e, fun α e => ?_⟩, fun _ => rfl⟩
  rw [map_smulₛₗ, smul_smul]
  change _ = (a * ρ α * a⁻¹) • a • d e
  rw [smul_smul, inv_mul_cancel_right]

/-! ### The decorated representations of a gluing of tetrahedra -/

section Gluing

open Ptolemy CategoryTheory

universe u v

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v} {g : TetrahedralGluing τ}
  (ι : C(↥(g.idealVerticesᶜ), Y)) (y₀ : Y)

/-- A vertex of a lifted tetrahedron is the matching vertex of the lifted tetrahedron across a face
that contains it. -/
inductive IsAcross : (Σ t : τ, Path.Homotopic.Quotient y₀ (ι (g.centre t)) × Fin 4) →
    (Σ t : τ, Path.Homotopic.Quotient y₀ (ι (g.centre t)) × Fin 4) → Prop
  | intro (f : τ × Fin 4) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre f.1))) (i : Fin 4)
      (h : i ≠ f.2) : IsAcross ⟨f.1, ξ, i⟩
        ⟨(g.partner f).1, ξ.trans ⟦(g.crossing f).map ι.continuous⟧, g.vertexMap f i⟩

/-- The vertices of the lifted triangulation: those of the lifted tetrahedra, matched across the
faces. -/
def LiftedVertex : Type _ :=
  Quot (IsAcross ι y₀)

/-- The `i`-th vertex of the lift of a tetrahedron `t` to which the class `ξ` of paths leads. -/
def LiftedVertex.mk (t : τ) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) (i : Fin 4) :
    LiftedVertex ι y₀ :=
  Quot.mk _ ⟨t, ξ, i⟩

/-- The composition of classes of paths is associative. -/
theorem trans_assoc {a b c d : Y} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) (r : Path.Homotopic.Quotient c d) : (p.trans q).trans r = p.trans (q.trans r) :=
  Category.assoc (W := FundamentalGroupoid.mk a) (X := FundamentalGroupoid.mk b)
    (Y := FundamentalGroupoid.mk c) (Z := FundamentalGroupoid.mk d) p q r

instance : MulAction (FundamentalGroup Y y₀) (LiftedVertex ι y₀) where
  smul p := Quot.map (fun x => ⟨x.1, (FundamentalGroup.toPath p⁻¹).trans x.2.1, x.2.2⟩) (by
    rintro _ _ ⟨f, ξ, i, h⟩
    exact (trans_assoc (FundamentalGroup.toPath p⁻¹) ξ _).subst
      (motive := fun ζ => IsAcross ι y₀ _ ⟨(g.partner f).1, ζ, g.vertexMap f i⟩) (.intro f _ i h))
  one_smul := by
    rintro ⟨t, ξ, i⟩
    exact congrArg (LiftedVertex.mk ι y₀ t · i) (Category.id_comp (X := FundamentalGroupoid.mk y₀)
      (Y := FundamentalGroupoid.mk _) ξ)
  mul_smul p q := by
    rintro ⟨t, ξ, i⟩
    refine congrArg (LiftedVertex.mk ι y₀ t · i) ?_
    rw [mul_inv_rev]
    exact trans_assoc (FundamentalGroup.toPath p⁻¹) (FundamentalGroup.toPath q⁻¹) ξ

/-- The decorated representations of a gluing of tetrahedra with the representation `ρ` are the
decorations of `ρ` at the vertices of the lifted triangulation. -/
theorem exists_equiv_decoratedRepresentation {n : ℕ}
    (ρ : FundamentalGroup Y y₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ) :
    ∃ e : {d : DecoratedRepresentation g ι y₀ n // d.rep = ρ} ≃
        Decoration ρ (unipotentSubgroup n) (LiftedVertex ι y₀),
      ∀ d t ξ i, e d (LiftedVertex.mk ι y₀ t ξ i) = d.1.coset t ξ i := by
  refine ⟨{
    toFun := fun d => ⟨Quot.lift (fun x => d.1.coset x.1 x.2.1 x.2.2) ?_, ?_⟩
    invFun := fun δ => ⟨⟨ρ, fun t ξ i => δ (LiftedVertex.mk ι y₀ t ξ i), ?_, ?_⟩, rfl⟩
    left_inv := ?_
    right_inv := ?_ }, fun _ _ _ _ => rfl⟩
  · rintro _ _ ⟨f, ξ, i, h⟩
    exact (d.1.coset_crossing f ξ i h).symm
  · rintro p ⟨t, ξ, i⟩
    refine (d.1.coset_equivariant p t ξ i).trans ?_
    rw [d.2]
  · intro f ξ i h
    exact congrArg δ (Quot.sound (.intro f ξ i h)).symm
  · intro p t ξ i
    exact map_smulₛₗ δ p (LiftedVertex.mk ι y₀ t ξ i)
  · rintro ⟨d, rfl⟩
    rfl
  · intro δ
    ext ⟨t, ξ, i⟩
    rfl

end Gluing

end Published3.DecorationSanity

end
