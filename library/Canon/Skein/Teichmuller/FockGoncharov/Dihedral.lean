import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet
import Canon.Skein.Teichmuller.FockGoncharov.Configuration

noncomputable section

open OnePoint

namespace CircularOrder

variable {α β : Type*}

/-- The reversed cyclic order: `b` lies between `a` and `c` iff it lies between `c` and `a` in
`o`. This is Mathlib's circular order on `αᵒᵈ`, read on `α` itself.
See more: fock-goncharov-moduli-local-systems, Definition 6.3.
Catalogue: qt-def-cyclic-order. -/
abbrev reverse (o : CircularOrder α) : CircularOrder α :=
  letI := o
  inferInstanceAs (CircularOrder αᵒᵈ)

/-- `(a, b, c, d)` is cyclically ordered by `o`: each of its four consecutive triples is strictly
cyclically ordered, so the four points are distinct and met in this order around the circle.
See more: fock-goncharov-moduli-local-systems, Definition 6.3.
Catalogue: qt-def-cyclic-order. -/
def IsCyclicQuadruple (o : CircularOrder α) (a b c d : α) : Prop :=
  letI := o
  sbtw a b c ∧ sbtw b c d ∧ sbtw c d a ∧ sbtw d a b

/-- The relation on cyclic orders of `α` identifying each cyclic order with its reverse.
See more: fock-goncharov-moduli-local-systems, Definition 6.4.
Catalogue: qt-def-dihedral-structure. -/
def reversalSetoid (α : Type*) : Setoid (CircularOrder α) where
  r o o' := o' = o ∨ o' = o.reverse
  iseqv := by
    refine ⟨fun o => .inl rfl, fun {o o'} h => ?_, fun {o o' o''} h h' => ?_⟩
    · rcases h with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]

end CircularOrder

/-- A dihedral structure on `α`: a cyclic order on `α` considered up to reversal. On a type with
at most two elements there is exactly one cyclic order, hence one dihedral structure; on three
points there are two cyclic orders and one dihedral structure; on four, six and three.
See more: fock-goncharov-moduli-local-systems, Definition 6.4.
Catalogue: qt-def-dihedral-structure. -/
def DihedralStructure (α : Type*) : Type _ := Quotient (CircularOrder.reversalSetoid α)

/-- The dihedral structure underlying a cyclic order.
See more: fock-goncharov-moduli-local-systems, Definition 6.4.
Catalogue: qt-def-dihedral-structure. -/
def CircularOrder.toDihedralStructure {α : Type*} (o : CircularOrder α) : DihedralStructure α :=
  Quotient.mk _ o

namespace DihedralStructure

variable {α β : Type*}

/-- `(a, b, c, d)` is cyclically ordered for the dihedral structure `D`: it is cyclically ordered
by a (equivalently, by either) cyclic order representing `D`, i.e. `(a, b, c, d)` or
`(d, c, b, a)` is cyclically ordered by any representative.
See more: fock-goncharov-moduli-local-systems, Definition 6.4.
Catalogue: qt-def-dihedral-structure. -/
def IsCyclicQuadruple (D : DihedralStructure α) (a b c d : α) : Prop :=
  Quotient.lift (s := CircularOrder.reversalSetoid α)
    (fun o => o.IsCyclicQuadruple a b c d ∨ o.IsCyclicQuadruple d c b a)
    (fun o o' h => by
      rcases h with rfl | rfl
      · rfl
      · simp only [CircularOrder.IsCyclicQuadruple, eq_iff_iff]; tauto) D

/-- A map `f : α → β` from a set with a dihedral structure `D` is positive for a notion `P` of
positive quadruple in `β` if it sends every cyclically ordered quadruple `(a, b, c, d)` of `D` to
a positive quadruple `(f a, f b, f c, f d)`. FG's case: `β = B(ℝ)` the real flag variety and
`P` positivity of quadruples of flags.
See more: fock-goncharov-moduli-local-systems, Definition 6.4.
Catalogue: qt-def-dihedral-structure. -/
def IsPositiveMap (D : DihedralStructure α) (P : β → β → β → β → Prop) (f : α → β) : Prop :=
  ∀ a b c d, D.IsCyclicQuadruple a b c d → P (f a) (f b) (f c) (f d)

open Matrix.SpecialLinearGroup MulAction in
/-- A map `β` from a set `α` carrying a dihedral structure `D` to the flag variety of
`SL_{n+1}(ℝ)` is positive if it sends every cyclically ordered quadruple `(a, b, c, d)` of `D` to
a positive quadruple of flags `(β(a), β(b), β(c), β(d))`. FG's `G` has trivial centre, so a
positive quadruple is one `PGL_{n+1}(ℝ)`-equivalent to `(B⁺, B⁻, u₀B⁻, u₀u₁B⁻)` with
`u₀, u₁ ∈ U⁺(ℝ>0)` (Definition 1.4): its `SL_{n+1}(ℝ)`-class is that of the tuple of the
conjugates `v_j = δ u_j δ⁻¹` by a diagonal `δ ∈ GL_{n+1}(ℝ)`, which fixes `B⁺` and `B⁻`. Only
type `A_n` (`G = PGL_{n+1}`) is treated, not a general split group `G`.
See more: fock-goncharov-moduli-local-systems, Definition 6.4.
Catalogue: qt-def-dihedral-structure. -/
def IsPositiveFlagMap (n : ℕ) (D : DihedralStructure α) (β : α → FlagVariety n ℝ) : Prop :=
  D.IsPositiveMap (fun a b c d => ∃ u : ℕ → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ,
    (∀ j, u j ∈ positiveUpperUnipotent) ∧ ∃ (dd : Fin (n + 1) → ℝˣ)
      (v : ℕ → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ),
      (∀ j, (v j : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        Matrix.diagonal (fun i => (dd i : ℝ)) * (u j : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
          Matrix.diagonal (fun i => (((dd i)⁻¹ : ℝˣ) : ℝ))) ∧
      configurationSpace.mk (G := Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)
        (positiveFlagTuple n v) = configurationSpace.mk ![a, b, c, d]) β

/-- The dihedral structure induced on `α` by an injection `f` into a set with a dihedral
structure: pull back a representing cyclic order along `f`.
See more: fock-goncharov-moduli-local-systems, p. 90, unnumbered.
Catalogue: qt-con-the-dihedral-structure-on-p-q. -/
def comap (f : α → β) (hf : Function.Injective f) : DihedralStructure β → DihedralStructure α :=
  Quotient.map (sa := CircularOrder.reversalSetoid β) (sb := CircularOrder.reversalSetoid α)
    (fun o => @CircularOrder.lift α β o f hf) fun o o' h => by
      rcases h with rfl | rfl
      exacts [.inl rfl, .inr rfl]

end DihedralStructure

namespace OnePoint

/-- The dihedral structure on `P¹(ℚ)` induced by the embedding `P¹(ℚ) ↪ P¹(ℝ)` from that of
`P¹(ℝ) = ∂ℍ` (the cyclic order `OnePoint.circularOrder` up to reversal).
See more: fock-goncharov-moduli-local-systems, p. 90, unnumbered.
Catalogue: qt-con-the-dihedral-structure-on-p-q. -/
def ratDihedralStructure : DihedralStructure (OnePoint ℚ) :=
  DihedralStructure.comap (OnePoint.map ((↑) : ℚ → ℝ))
    (fun x y h => by
      induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
        simp_all only [map_infty, map_some, infty_ne_coe, coe_ne_infty, some_eq_iff, Rat.cast_inj])
    (inferInstance : CircularOrder (OnePoint ℝ)).toDihedralStructure

end OnePoint
