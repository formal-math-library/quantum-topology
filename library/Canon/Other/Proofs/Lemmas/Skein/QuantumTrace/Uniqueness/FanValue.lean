import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.Agreement
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Separated
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Values on separated arcs between different sides of a triangle

For vertical arcs between different sides of an ideal triangle, one passing below the next, the
value of an assignment that respects isotopy, reverses stacking and has the corner values is zero
when some arc has the vanishing signs and otherwise a non-zero multiple of a monomial. So it is
triangular in the signs of the arcs. The values of a family with the Elementary values are such
an assignment.
-/

noncomputable section

open scoped Manifold

namespace Canon

open Skein BasedQuantumTorus

variable {K : Type*} [Field K] {ω : Kˣ}

/-- A monomial times a unit is not zero. -/
theorem unit_smul_monomial_ne_zero {ι : Type*} [Fintype ι] {L : Matrix ι ι ℤ} {c : K}
    (hc : IsUnit c) (a : ι → ℤ) : c • monomial ω L a ≠ 0 := by
  rw [← basis_apply]
  exact smul_ne_zero hc.ne_zero ((basis ω L).ne_zero a)

namespace IdealTriangulation

variable {P : MarkedSurface} (T : IdealTriangulation P)

/-- An assignment to stated tangles of elements of the Chekhov–Fock algebra that respects isotopy,
sends the empty tangle to one, reverses stacking and has the corner values. -/
structure IsCornerAssignment (ω : Kˣ)
    (v : StatedTangle P.punctured → T.gluing.ChekhovFockAlgebra ω) : Prop where
  eq_of_isIsotopic : ∀ {α β : StatedTangle P.punctured}, α.IsIsotopic β → v α = v β
  map_empty : v (StatedTangle.empty _) = 1
  map_stack : ∀ α β : StatedTangle P.punctured, v (β.stack α) = v α * v β
  cornerValues : T.HasCornerValues ω v

variable {T} {v v' : StatedTangle P.punctured → T.gluing.ChekhovFockAlgebra ω}

/-- Separated vertical arcs between different sides: zero at the vanishing signs, and otherwise a
non-zero multiple of a monomial, in both cases the same for every such assignment. Here `lead i`
names the end of arc `i` on the later side. -/
theorem IsCornerAssignment.exists_value_eq_of_separated (hv : T.IsCornerAssignment ω v)
    (α : StatedTangle P.punctured) (hloop : α.numLoops = 0)
    (hinj : ∀ i, Set.InjOn (fun t => (α.arc i t).proj.1) (Set.Icc 0 1))
    (hvert : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (α.arc i t).vector = (0, c))
    (lead : Fin α.numArcs → Bool) (hlead : ∀ i, ∃ t n,
      T.EndOnEdge α.toTangle (i, lead i) (T.gluing.side t (n + 1)) ∧
      T.EndOnEdge α.toTangle (i, !lead i) (T.gluing.side t n))
    (r : Fin α.numArcs → ℝ) (hr : Function.Injective r)
    (hsep : ∀ i j, r i < r j → α.IsBelow i j) :
    ((∃ i, α.state (i, lead i) = -1 ∧ α.state (i, !lead i) = 1) → v α = 0) ∧
    ((¬∃ i, α.state (i, lead i) = -1 ∧ α.state (i, !lead i) = 1) →
      ∃ c : K, IsUnit c ∧ ∃ a, v α = c • monomial ω T.gluing.skewAdjacency a) ∧
    ∀ v', T.IsCornerAssignment ω v' → v' α = v α := by
  classical
  obtain ⟨k, hn⟩ : ∃ k, α.numArcs = k := ⟨_, rfl⟩
  induction k generalizing α with
  | zero =>
    have he : α.IsIsotopic (StatedTangle.empty P.punctured) := by
      refine StatedTangle.isIsotopic_of_support_eq ?_ fun p => (Fin.cast hn p.1).elim0
      ext x
      simp only [Tangle.support, Set.mem_union, Set.mem_iUnion]
      exact ⟨fun h => h.elim (fun ⟨i, _⟩ => (Fin.cast hloop i).elim0)
          fun ⟨i, _⟩ => (Fin.cast hn i).elim0,
        fun h => h.elim (fun ⟨i, _⟩ => i.elim0) fun ⟨i, _⟩ => i.elim0⟩
    refine ⟨fun ⟨i, _⟩ => (Fin.cast hn i).elim0, fun _ => ⟨1, isUnit_one, 0, ?_⟩, fun v' hv' => by
      rw [hv.eq_of_isIsotopic he, hv.map_empty, hv'.eq_of_isIsotopic he, hv'.map_empty]⟩
    rw [hv.eq_of_isIsotopic he, hv.map_empty, monomial_zero, one_smul]
  | succ k ih =>
    have : Nonempty (Fin α.numArcs) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max r
    let f : Fin 1 → Fin α.numArcs := fun _ => i₀
    let φ : Fin k → Fin α.numArcs := fun j => Fin.cast hn.symm (Fin.succAbove (Fin.cast hn i₀) j)
    have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
    have hφ : Function.Injective φ :=
      (Fin.cast_injective _).comp Fin.succAbove_right_injective
    have hne : ∀ j, φ j ≠ i₀ := fun j h =>
      Fin.succAbove_ne (Fin.cast hn i₀) j (Fin.ext (congrArg Fin.val h :))
    have hbij : Function.Bijective (Fin.append f φ) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hn, add_comm]⟩
      exact Fin.append_injective_iff.2 ⟨hf, hφ, fun a b h => hne b h.symm⟩
    have hlt : ∀ i j, α.IsBelow (φ j) (f i) := fun i j =>
      hsep _ _ (lt_of_le_of_ne (hi₀ _) fun e => hne j (hr e))
    have hcases : ∀ i, i = i₀ ∨ ∃ j, φ j = i := fun i => by
      obtain ⟨x, rfl⟩ := hbij.2 i
      induction x using Fin.addCases with
      | left a => exact .inl (Fin.append_left _ _ _)
      | right b => exact .inr ⟨b, (Fin.append_right _ _ _).symm⟩
    have hsplit : ∀ v', T.IsCornerAssignment ω v' →
        v' α = v' (α.part φ hφ) * v' (α.part f hf) := fun v' hv' => by
      rw [← hv'.eq_of_isIsotopic (α.isIsotopic_stack_part hloop hf hφ hbij hlt), hv'.map_stack]
    obtain ⟨ih0, ih1, ih2⟩ := ih (α.part φ hφ) rfl (fun i => hinj _) (fun i => hvert _)
      (fun j => lead (φ j)) (fun j => hlead (φ j)) (r ∘ φ) (hr.comp hφ)
      (fun i j h => hsep _ _ h) rfl
    obtain ⟨t, n, hp, hq⟩ := hlead i₀
    have hval : ∀ v', T.IsCornerAssignment ω v' → _ := fun v' hv' =>
      hv'.cornerValues (α.part f hf) (0, lead i₀) (0, !lead i₀)
        ⟨rfl, rfl, fun i => ⟨hinj _, hvert _⟩⟩ (by simp) t n hp hq
    have harc := hval v hv
    refine ⟨?_, ?_, fun v' hv' => ?_⟩
    · rintro ⟨i, hi⟩
      rw [hsplit v hv]
      rcases hcases i with rfl | ⟨j, rfl⟩
      · rw [harc, if_pos hi, mul_zero]
      · rw [ih0 ⟨j, hi⟩, zero_mul]
    · intro hgood
      obtain ⟨c, hc, a, ha⟩ := ih1 fun ⟨j, hj⟩ => hgood ⟨φ j, hj⟩
      rw [hsplit v hv, ha, harc, if_neg fun h => hgood ⟨i₀, h⟩, smul_mul_assoc,
        monomial_mul_monomial, smul_smul]
      exact ⟨_, hc.mul (Units.isUnit _), _, rfl⟩
    · rw [hsplit v' hv', hsplit v hv, ih2 v' hv', hval v' hv', harc]

end IdealTriangulation

namespace TraceFamily

variable {ω : ℂˣ}

/-- On an ideal triangle the values of a family with the Elementary values are a corner
assignment. -/
theorem isCornerAssignment {Tr : TraceFamily ω} (hE : HasElementaryValues ω Tr.value)
    {P : MarkedSurface} (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (hS : ConnectedSpace P.carrier) : T.IsCornerAssignment ω (Tr.value P T hS) :=
  ⟨fun h => Tr.value_eq_of_isIsotopic T hS h, Tr.value_empty_eq_one T hS,
    Tr.value_stack_eq_mul T hS, (hE P T hS hP).1⟩

end TraceFamily

end Canon
