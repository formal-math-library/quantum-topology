import Canon.Other.Proofs.Lemmas.Combinatorics.ColourCount
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.ColourBound
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.DualColour
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Colours

/-!
# The numbers of states of graphs coloured by a colour family

The rank of the invariants kept by a line of coloured ends is the multiplicity of the trivial
colour in the product of their characters. So a colour family is a system of colours for counting
states, and its graph counts are those of that system.

## Main definitions

* `Canon.RepQFd.ColourFamily.colourCount`: the system of colours of a family.

## Main statements

* `Canon.RepQFd.ColourFamily.endsRank_eq`
* `Canon.RepQFd.ColourFamily.graphStateCount_eq`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.RepQFd

open WeightRepresentation

universe w

variable {I : Type w} {D : CartanDatum I} {X : Type} [AddCommGroup X] {R : RootDatum D X} {d : ℕ}
  [Module.Free ℤ X] [Module.Finite ℤ X] (F : ColourFamily R d) {N : ℕ}

namespace ColourFamily

/-- The colours at the ends of a line, those of ends that do not point in dualised. -/
def endColours (hD : D.IsFiniteType) (hd : 0 < d) (s : List (X × Bool)) : List X :=
  s.map fun a => bif a.2 then a.1 else F.dualColour hD hd a.1

/-- The product of the endomorphisms along a line is idempotent up to the product of the
scalars. -/
theorem comp_self_endsProj : ∀ s : List (X × Bool),
    Skein.endsProj F.proj s ≫ Skein.endsProj F.proj s =
      (s.map fun a => F.scalar a.1).prod • Skein.endsProj F.proj s
  | [] => (Category.comp_id _).trans (one_smul _ _).symm
  | (a, true) :: s => comp_self_tensorHom (F.proj_comp a) (comp_self_endsProj s)
  | (a, false) :: s =>
    comp_self_tensorHom (comp_self_rightAdjointMate (F.proj_comp a)) (comp_self_endsProj s)

theorem character_proj (μ : X) :
    character (F.proj μ) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar μ) • F.colourCharacter μ :=
  (smul_inv_smul₀ (by simpa using F.scalar_ne_zero μ) _).symm

variable (hD : D.IsFiniteType) (hd : 0 < d)

/-- The character of the product of the endomorphisms along a line. -/
theorem character_endsProj : ∀ (s : List (X × Bool)), (∀ a ∈ s, a.1 ∈ F.colours N) →
    character (Skein.endsProj F.proj s) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (s.map fun a => F.scalar a.1).prod •
        ((F.endColours hD hd s).map F.colourCharacter).prod
  | [], _ => character_id_unit.trans (by simp [endColours])
  | (a, true) :: s, hs =>
    ((character_tensorHom (F.proj a) (Skein.endsProj F.proj s)).trans
      (congrArg₂ (· * ·) (F.character_proj a)
        (character_endsProj s (List.forall_mem_cons.1 hs).2))).trans
      (by simp only [endColours, List.map_cons, List.prod_cons, map_mul, smul_mul_smul_comm,
        cond_true])
  | (a, false) :: s, hs =>
    ((character_tensorHom ((F.proj a)ᘁ) (Skein.endsProj F.proj s)).trans
      (congrArg₂ (· * ·) (F.character_rightAdjointMate_proj hD hd (List.forall_mem_cons.1 hs).1)
        (character_endsProj s (List.forall_mem_cons.1 hs).2))).trans
      (by simp only [endColours, List.map_cons, List.prod_cons, map_mul, smul_mul_smul_comm,
        cond_false])

/-- The rank at a vertex is the multiplicity of the trivial colour. -/
theorem endsRank_eq (s : List (X × Bool)) (hs : ∀ a ∈ s, a.1 ∈ F.colours N) :
    (Skein.endsRank ℤ[T;T⁻¹] F.proj s : FractionRing ℤ[T;T⁻¹]) =
      F.multiplicity hD ((F.endColours hD hd s).map F.colourCharacter).prod := by
  have hr : (s.map fun a => F.scalar a.1).prod ≠ 0 :=
    List.prod_ne_zero fun h => by
      obtain ⟨a, -, ha⟩ := List.mem_map.1 h
      exact F.scalar_ne_zero _ ha
  rw [Skein.endsRank, F.finrank_range_leftComp hD hd hr (F.comp_self_endsProj s),
    F.character_endsProj hD hd s hs, map_smul, smul_eq_mul, inv_mul_cancel_left₀]
  simpa using hr

open Classical in
/-- The dimension of a colour. -/
def colourSize (μ : X) : ℕ :=
  if h : ∃ N, μ ∈ F.colours N then
    Module.finrank (FractionRing ℤ[T;T⁻¹]) (F.exists_generator h.choose_spec).choose.rep.space
  else 0

theorem totalWeight_colourCharacter {μ : X} (hμ : μ ∈ F.colours N) :
    totalWeight X (F.colourCharacter μ) = (F.colourSize μ : FractionRing ℤ[T;T⁻¹]) := by
  rw [colourSize, dif_pos ⟨N, hμ⟩]
  set g := (F.exists_generator (⟨N, hμ⟩ : ∃ N, μ ∈ F.colours N).choose_spec).choose
  obtain ⟨p, -, hp, he⟩ :=
    (F.exists_generator (⟨N, hμ⟩ : ∃ N, μ ∈ F.colours N).choose_spec).choose_spec
  have hs : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar μ) ≠ 0 := by
    simpa using F.scalar_ne_zero μ
  rw [colourCharacter, map_smul, totalWeight_character, smul_eq_mul, ← LinearMap.trace_baseChange,
    ← mapBaseChange_toLinearMap, he, WeightRepresentation.smul_toLinearMap, map_smul, smul_eq_mul,
    inv_mul_cancel_left₀ hs, comp_toLinearMap, LinearMap.trace_comp_comm', ← comp_toLinearMap, hp,
    id_toLinearMap, LinearMap.trace_id]

theorem mul_mem_span {M : ℕ} {a b : X} (ha : a ∈ F.colours N) (hb : b ∈ F.colours M)
    (hD : D.IsFiniteType) (hd : 0 < d) :
    F.colourCharacter a * F.colourCharacter b ∈ Submodule.span (FractionRing ℤ[T;T⁻¹])
      (F.colourCharacter '' (F.colours (N + M) : Set X)) := by
  have h := F.character_mem_span hD hd (F.proj a ⊗ₘ F.proj b)
  rw [character_tensorHom, F.character_proj, F.character_proj, smul_mul_smul_comm,
    Submodule.smul_mem_iff _ (mul_ne_zero (by simpa using F.scalar_ne_zero a)
      (by simpa using F.scalar_ne_zero b))] at h
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (F.colours_mono
    ((level_tensor _ _).trans (Nat.add_le_add (F.level_obj ha) (F.level_obj hb)))))) h

variable {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)]

/-- A colour family as a system of colours for counting. -/
def colourCount (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b)
    (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) :
    ColourCount X (FractionRing ℤ[T;T⁻¹]) (AddMonoidAlgebra (FractionRing ℤ[T;T⁻¹]) X) where
  char := F.colourCharacter
  dual := F.dualColour hD hb.pos
  colours := F.colours
  trivialColour := 0
  mult := F.multiplicity hD
  count s := Skein.endsRank ℤ[T;T⁻¹] F.proj (s.toList.map fun a => (a, true))
  dim := totalWeight X
  size := F.colourSize
  colours_mono := F.colours_mono
  trivial_mem := F.zero_mem
  char_trivial := F.colourCharacter_zero hD hb.pos
  dual_mem := fun h => F.dualColour_mem hD hb.pos h
  dual_dual := fun h => F.dualColour_dualColour hD hb.pos h
  dual_trivial := F.dualColour_zero hD hb.pos
  mult_char_mul := fun ha ha' => F.multiplicity_mul hD hb hbr ha ha'
  count_eq := fun {N} s hs => by
    rw [F.endsRank_eq hD hb.pos _ fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact hs x (Multiset.mem_toList.1 hx)]
    conv_rhs => rw [← Multiset.coe_toList s, Multiset.map_coe, Multiset.prod_coe]
    rw [endColours, List.map_map, List.map_map]
    rfl
  mul_mem_span := fun ha ha' => F.mul_mem_span ha ha' hD hb.pos
  dim_char := fun h => F.totalWeight_colourCharacter h
  exists_polynomial_bound := by
    obtain ⟨c, p, hcp⟩ := F.exists_bound hD hb.pos
    refine ⟨c, p, fun N => ⟨(hcp N).1, fun a ha => ?_⟩⟩
    have h : ∃ N, a ∈ F.colours N := ⟨N, ha⟩
    rw [colourSize, dif_pos h]
    set g := (F.exists_generator h.choose_spec).choose
    exact ⟨Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, g.self.ne_zero⟩, (hcp N).2 a ha g⟩

open Classical in
/-- The number of states of a graph is that of the system of colours. -/
theorem graphStateCount_eq (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b)
    (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) {Vertex Edge : Type} [Fintype Vertex]
    [Fintype Edge] (endPoint : Edge × Bool → Vertex) (ends : Vertex → List (Edge × Bool))
    (hends : ∀ v, (ends v).Nodup ∧ ∀ a, a ∈ ends v ↔ endPoint a = v) (N : ℕ) :
    Skein.graphStateCount ℤ[T;T⁻¹] F.proj F.colours ends N =
      (F.colourCount hD hb hbr).stateCount endPoint N := by
  refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun v _ =>
    Nat.cast_injective (R := FractionRing ℤ[T;T⁻¹]) ?_
  rw [F.endsRank_eq hD hb.pos _ fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact (c x.1).2]
  refine Eq.trans ?_ ((F.colourCount hD hb hbr).count_eq _ fun a ha =>
    (F.colourCount hD hb hbr).mem_colours_of_mem_vertexColours _ _ v ha).symm
  refine congrArg (F.multiplicity hD) ?_
  have e : ((ends v : List (Edge × Bool)) : Multiset (Edge × Bool)) =
      (Finset.univ.filter fun x : Edge × Bool => endPoint x = v).val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 (hends v).1) (Finset.nodup _)).2 fun a => by
      simp [(hends v).2]
  rw [ColourCount.vertexColours, ← e, Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe,
    endColours, List.map_map, List.map_map, List.map_map]
  rfl

end ColourFamily

end Canon.RepQFd

end
