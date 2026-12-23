import Canon.Topology.Category.CompactlyGenerated.SmashMonoidal

universe u

open CategoryTheory MonoidalCategory KTop Topology OnePoint

namespace KTopStar.SmashMonoidalSanity

attribute [local instance] instMonoidal instBraided instSymmetric

/-- Row (a): the tensor of the instance is the smash, by `rfl`. -/
theorem tensorObj_eq (A B : Obj.{u}) : A ⊗ B = smash A B := rfl

/-- Row (a): the unit of the instance is `S⁰`, by `rfl`. -/
theorem tensorUnit_eq : 𝟙_ Obj.{u} = S0.{u} := rfl

/-- Row (b): `(f ⊗ g) [a, b] = [f a, g b]`. -/
theorem tensorHom_apply {A A' B B' : Obj.{u}} (f : A ⟶ A') (g : B ⟶ B') (a : A.right)
    (b : B.right) : ap (f ⊗ₘ g).right (smk a b) = smk (ap f.right a) (ap g.right b) := rfl

/-- The tensor of maps, the associator and the unitors on points. -/
theorem assoc_apply {A B C : Obj.{u}} (a : A.right) (b : B.right) (c : C.right) :
    ap (α_ A B C).hom.right (smk (smk a b) c) = smk a (smk b c) := rfl

/-- The discrete three-point based space `{∗ = 0, x = 1, y = 2}`. -/
abbrev A3 : Obj.{u} := ofPt (kify (ULift.{u} (Fin 3))) (toK ⟨0⟩)

/-- The point `i` of `A3`. -/
abbrev pt3 (i : Fin 3) : A3.{u}.right := toK (T := ULift.{u} (Fin 3)) ⟨i⟩

/-- The index in `Fin 3` of a point of `A3`. -/
def idx3 (p : A3.{u}.right) : Fin 3 := (fromK (T := ULift.{u} (Fin 3)) p).down

/-- `α [[x, y], ∗'] = [x, [y, ∗']]` at three distinct points of `A3`, `S⁰`, `A3`
(not all equal, none the basepoint). -/
theorem assoc_apply_distinct :
    ap (α_ A3.{u} S0.{u} A3.{u}).hom.right (smk (smk (pt3 1) s0one) (pt3 2)) =
      smk (pt3 1) (smk s0one (pt3 2)) := rfl

/-- Row (b): `λ [1, a] = a` at the instance. -/
theorem lunit_apply {A : Obj.{u}} (a : A.right) : ap (λ_ A).hom.right (smk s0one a) = a := rfl

/-- Row (b): `ρ [a, 1] = a` at the instance. -/
theorem runit_apply {A : Obj.{u}} (a : A.right) : ap (ρ_ A).hom.right (smk a s0one) = a := rfl

/-- Row (b): `β [a, b] = [b, a]` at the instance. -/
theorem braid_apply {A B : Obj.{u}} (a : A.right) (b : B.right) :
    ap (β_ A B).hom.right (smk a b) = smk b a := rfl

/-- The symmetry, read through Mathlib's `SymmetricCategory`. -/
theorem braid_symm (A B : Obj.{u}) : (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) :=
  SymmetricCategory.symmetry A B

/-- Row (c): in `A3 ∧ A3`, `[x, y] ≠ [y, x]` (neither pair lies in the wedge). -/
theorem smk_swap_ne : smk (pt3 1) (pt3 2) ≠ smk (A := A3.{u}) (B := A3.{u}) (pt3 2) (pt3 1) :=
  fun h ↦ by
    rcases (smashMkEqIff A3 A3 _ _ _ _).1 h with ⟨h1, _⟩ | ⟨hw, _⟩
    · exact absurd (congrArg idx3 h1) (by decide)
    · rcases hw with w | w
      · exact absurd (congrArg idx3 w) (by decide)
      · exact absurd (congrArg idx3 w) (by decide)

/-- Row (c): in `A3 ∧ A3`, `[x, ∗] = [∗, y]` (both in the wedge). -/
theorem smk_wedge_eq : smk (pt3 1) (pt3 0) = smk (A := A3.{u}) (B := A3.{u}) (pt3 0) (pt3 2) :=
  (smashMkEqIff A3 A3 _ _ _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)

/-- A subset of `I` holding `1` and not `0` is not clopen (`I` is connected). -/
theorem not_isClopen_I (s : Set unitInterval) (h1 : (1 : unitInterval) ∈ s)
    (h0 : (0 : unitInterval) ∉ s) : ¬ IsClopen s := fun hs ↦ by
  rcases isClopen_iff.1 hs with he | hu
  · rw [he] at h1
    exact h1
  · rw [hu] at h0
    exact h0 trivial

/-- The interval `|Δ¹|` based at `0`. -/
abbrev Ib : Obj.{u} := ofPt Iobj.{u} ⟨0⟩

/-- Row (t), a second, non-trivial inhabitant (cards 4, 5): `S⁰ ∧ |Δ¹|` is not discrete.
Were it, `{[1, 1]}` would be open, and its preimage `{1}` under the continuous `λ⁻¹` would be a
clopen of the connected `I`. -/
theorem smash_S0_Ib_not_discrete : ¬ DiscreteTopology (smashK S0.{u} Ib.{u}) := fun hd ↦ by
  have hU : IsOpen (lunitInvFun Ib.{u} ⁻¹' {smk s0one (⟨1⟩ : Iobj.{u})}) :=
    (lunitInvFun_continuous Ib).isOpen_preimage _ (isOpen_discrete _)
  have hpre : lunitInvFun Ib.{u} ⁻¹' {smk s0one (⟨1⟩ : Iobj.{u})} = {(⟨1⟩ : Iobj.{u})} := by
    ext a
    constructor
    · intro h
      exact congrArg (lunitFun Ib) h
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      rfl
  rw [hpre] at hU
  have hI : ULift.up ⁻¹' {(⟨1⟩ : ULift.{u} unitInterval)} = ({1} : Set unitInterval) := by
    ext x
    exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ congrArg ULift.up h⟩
  have hcl : IsClosed ({1} : Set unitInterval) := isClosed_singleton
  exact not_isClopen_I {1} rfl (fun h ↦ absurd (congrArg Subtype.val h) zero_ne_one)
    ⟨hcl, hI ▸ hU.preimage continuous_uliftUp⟩

end KTopStar.SmashMonoidalSanity

