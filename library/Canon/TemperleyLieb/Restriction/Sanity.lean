import Canon.TemperleyLieb.Restriction
import Canon.TemperleyLieb.StandardLinkModule.Sanity
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Lemmas.TemperleyLieb.LinkState

/-!
# Tests for the standard inclusion and for the restriction of modules

The standard inclusion sends each generator to the generator with the same index, and it is the
only homomorphism of algebras that does so. It sends the basis vector of a diagram to that of the
diagram with one more strand on the right, it is injective, it keeps the coefficient of the
identity diagram, and it is not surjective: the last generator is not in its image.

The restriction of a module has the same elements and the same addition; an element of the
smaller algebra acts as its image under the inclusion, so that a generator acts as the generator
with the same index. On the standard module `V_{3,1}` restricted to two strands, the generator
moves the link from the points `1`, `2` to the points `0`, `1`, as the first generator on three
strands does; so does the first generator on three strands on the link module on four points.
-/

namespace TemperleyLiebB.RestrictionSanity

open Sum

universe v u

/-! ### The standard inclusion -/

section Inclusion

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- **The inclusion sends a generator to the generator with the same index.** -/
theorem inclusion_gen (i : ℕ) (h : i + 1 < n) :
    TL.inclusion k δ n (TL.gen k δ i h) = TL.gen k δ i (Nat.lt_succ_of_lt h) :=
  TL.addStrand_gen i h

/-- **The inclusion is determined by its values on the generators.** A homomorphism of algebras
that sends every generator to the generator with the same index is the standard inclusion. -/
theorem eq_inclusion_of_gen (f : TL k δ n →ₐ[k] TL k δ (n + 1))
    (hf : ∀ (i : ℕ) (h : i + 1 < n), f (TL.gen k δ i h) = TL.gen k δ i (Nat.lt_succ_of_lt h)) :
    f = TL.inclusion k δ n := by
  refine AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [hf i hi, inclusion_gen]

/-- On diagrams the inclusion adds a vertical strand on the right. -/
theorem inclusion_basis (D : Diagram n n) :
    TL.inclusion k δ n (TL.basis k δ n D) = TL.basis k δ (n + 1) (D.tensor (Diagram.id 1)) :=
  TL.addStrand_basis D

/-- Adding a strand on the right loses nothing. -/
theorem tensor_id_injective :
    Function.Injective fun D : Diagram n n => D.tensor (Diagram.id 1) := by
  intro D D' h
  apply Subtype.ext
  have h' : tensorPartner D.1 (idPartner 1) = tensorPartner D'.1 (idPartner 1) :=
    congrArg Subtype.val h
  rw [← dropStrand_tensorPartner D.1, h', dropStrand_tensorPartner]

/-- Adding a strand, as a map of combinations of diagrams: every diagram gets a vertical strand
on the right, and the coefficients are kept. -/
theorem tensorLin_id_eq_mapDomain (x : Diagram n n →₀ k) :
    tensorLin x (Finsupp.single (Diagram.id 1) (1 : k)) =
      Finsupp.mapDomain (fun D : Diagram n n => D.tensor (Diagram.id 1)) x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply, Finsupp.mapDomain_zero]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, Finsupp.mapDomain_add]
  | single D r => rw [tensorLin_single_single, mul_one, Finsupp.mapDomain_single]

/-- **The inclusion is injective.** -/
theorem inclusion_injective : Function.Injective (TL.inclusion k δ n) := by
  have key : ∀ x y : Diagram n n →₀ k,
      tensorLin x (Finsupp.single (Diagram.id 1) (1 : k)) =
        tensorLin y (Finsupp.single (Diagram.id 1) (1 : k)) → x = y := by
    intro x y h
    rw [tensorLin_id_eq_mapDomain, tensorLin_id_eq_mapDomain] at h
    exact Finsupp.mapDomain_injective tensor_id_injective h
  intro x y h
  exact key x y h

/-- The inclusion keeps the coefficient of the identity diagram. -/
theorem eps_inclusion (x : TL k δ n) :
    TL.eps k δ (n + 1) (TL.inclusion k δ n x) = TL.eps k δ n x :=
  TL.eps_addStrand x

/-- **The inclusion is not surjective**: the last generator of the algebra on `n + 2` strands is
not the image of an element of the algebra on `n + 1` strands. -/
theorem gen_last_not_mem_range [Nontrivial k] :
    TL.gen k δ n (Nat.lt_succ_self (n + 1)) ∉ Set.range (TL.inclusion k δ (n + 1)) := by
  have key : ∀ x : Diagram (n + 1) (n + 1) →₀ k,
      tensorLin x (Finsupp.single (Diagram.id 1) (1 : k)) ≠
        Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1 := by
    intro x hx
    rw [tensorLin_id_eq_mapDomain] at hx
    have h1 := congrArg
      (fun y : Diagram (n + 2) (n + 2) →₀ k => y (Diagram.cupCap n (Nat.lt_succ_self (n + 1)))) hx
    simp only [Finsupp.single_eq_same] at h1
    rw [Finsupp.mapDomain_of_notMem_range] at h1
    · exact zero_ne_one h1
    · rintro ⟨D, hD⟩
      have h2 := congrArg (fun d : Diagram (n + 2) (n + 2) => d.1 (inr (Fin.last (n + 1)))) hD
      have h3 : (D.tensor (Diagram.id 1)).1 (inr (Fin.last (n + 1))) = inl (Fin.last (n + 1)) :=
        tensorPartner_id_one_inr_last D.1
      have h4 : (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).1 (inr (Fin.last (n + 1))) =
          inr ⟨n, Nat.lt_of_succ_lt (Nat.lt_succ_self (n + 1))⟩ :=
        cupCapPartner_inr_right n (Nat.lt_succ_self (n + 1))
      simp only [h3, h4] at h2
      exact Sum.inl_ne_inr h2
  rintro ⟨x, hx⟩
  exact key x hx

/-- On two strands the inclusion sends the generator to the first generator on three strands. -/
theorem inclusion_gen_two :
    TL.inclusion ℚ 2 2 (TL.gen ℚ 2 0 (Nat.lt_succ_self 1)) = TL.gen ℚ 2 0 (by decide) :=
  inclusion_gen 0 _

/-- On three strands the inclusion sends the first generator to the first generator on four
strands, and not to the second one. -/
theorem inclusion_gen_three :
    TL.inclusion ℚ 2 3 (TL.gen ℚ 2 0 (by decide)) = TL.gen ℚ 2 0 (by decide) :=
  inclusion_gen 0 _

end Inclusion

/-! ### Restriction -/

section Restrict

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ} {V : ModuleCat.{v} (TL k δ (n + 1))}

/-- **The restricted action.** An element of the algebra on `n` strands acts on the restriction
as its image under the standard inclusion acts on the module. -/
theorem smul_of (a : TL k δ n) (x : V) :
    a • TL.restrict.of k δ x = TL.restrict.of k δ (TL.inclusion k δ n a • x) :=
  rfl

/-- A generator acts on the restriction as the generator with the same index acts on the
module. -/
theorem gen_smul_of (i : ℕ) (h : i + 1 < n) (x : V) :
    TL.gen k δ i h • TL.restrict.of k δ x =
      TL.restrict.of k δ (TL.gen k δ i (Nat.lt_succ_of_lt h) • x) := by
  rw [smul_of, inclusion_gen]

/-- The restriction has the same elements as the module. -/
theorem of_bijective : Function.Bijective (TL.restrict.of k δ (V := V)) :=
  Function.bijective_id

/-- The restriction has the same addition as the module. -/
theorem of_add (x y : V) :
    TL.restrict.of k δ (x + y) = TL.restrict.of k δ x + TL.restrict.of k δ y :=
  rfl

/-- The unit of the smaller algebra acts as the identity on the restriction. -/
theorem one_smul_of (x : V) : (1 : TL k δ n) • TL.restrict.of k δ x = TL.restrict.of k δ x := by
  rw [smul_of, map_one, one_smul]

/-- **The restriction of the algebra on `n + 1` strands as a module over itself.** A generator
of the algebra on `n` strands sends the unit to the generator with the same index. -/
theorem gen_smul_of_one (i : ℕ) (h : i + 1 < n) :
    TL.gen k δ i h •
        TL.restrict.of k δ (V := ModuleCat.of (TL k δ (n + 1)) (TL k δ (n + 1))) 1 =
      TL.restrict.of k δ (V := ModuleCat.of (TL k δ (n + 1)) (TL k δ (n + 1)))
        (TL.gen k δ i (Nat.lt_succ_of_lt h)) := by
  rw [gen_smul_of]
  exact congrArg (TL.restrict.of k δ) (mul_one _)

end Restrict

section Values

open StandardLinkModuleSanity

/-- On the algebra on three strands, restricted to two strands, the generator sends the unit to
the first generator on three strands. -/
theorem gen_smul_of_one_two :
    TL.gen ℚ 2 0 (Nat.lt_succ_self 1) •
        TL.restrict.of ℚ 2 (V := ModuleCat.of (TL ℚ 2 3) (TL ℚ 2 3)) 1 =
      TL.restrict.of ℚ 2 (V := ModuleCat.of (TL ℚ 2 3) (TL ℚ 2 3)) (TL.gen ℚ 2 0 (by decide)) :=
  gen_smul_of_one 0 _

/-- On the algebra on four strands, restricted to three strands, the first generator sends the
unit to the first generator on four strands, and not to the second one. -/
theorem gen_smul_of_one_three :
    TL.gen ℚ 2 0 (show 0 + 1 < 3 by decide) •
        TL.restrict.of ℚ 2 (V := ModuleCat.of (TL ℚ 2 4) (TL ℚ 2 4)) 1 =
      TL.restrict.of ℚ 2 (V := ModuleCat.of (TL ℚ 2 4) (TL ℚ 2 4)) (TL.gen ℚ 2 0 (by decide)) :=
  gen_smul_of_one 0 _

/-- **The restriction of `V_{3,1}` to two strands.** The generator of the algebra on two strands
sends the coset of the link state with the link `1`–`2` to the coset of the link state with the
link `0`–`1`. -/
theorem gen_smul_of_mk_link_right
    (h : linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 3) 1 (by decide)).linkState 1) ∈ linkFiltration ℚ 2 3 1)
    (h' : linkModule.of ℚ 2 (Finsupp.single
      (Diagram.cupCap (n := 3) 0 (by decide)).linkState 1) ∈ linkFiltration ℚ 2 3 1) :
    TL.gen ℚ 2 0 (Nat.lt_succ_self 1) •
      TL.restrict.of ℚ 2 (standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single
        (Diagram.cupCap (n := 3) 1 (by decide)).linkState 1)) h) =
      TL.restrict.of ℚ 2 (standardLinkModule.mk ℚ 2 (linkModule.of ℚ 2 (Finsupp.single
        (Diagram.cupCap (n := 3) 0 (by decide)).linkState 1)) h') := by
  rw [gen_smul_of, gen_zero_smul_mk_link_right h h']

/-- **The restriction of the link module on three points to two strands.** The generator of the
algebra on two strands sends the link state with the link `1`–`2` to the link state with the
link `0`–`1`. -/
theorem gen_smul_of_link_right :
    TL.gen ℚ 2 0 (Nat.lt_succ_self 1) • TL.restrict.of ℚ 2 (linkModule.of ℚ 2
        (Finsupp.single (Diagram.cupCap (n := 3) 1 (by decide)).linkState 1)) =
      TL.restrict.of ℚ 2 (linkModule.of ℚ 2
        (Finsupp.single (Diagram.cupCap (n := 3) 0 (by decide)).linkState 1)) := by
  rw [gen_smul_of]
  exact congrArg (TL.restrict.of ℚ 2) LinkModuleSanity.gen_zero_smul_of_link_right_rat

/-- **The restriction of the link module on four points to three strands.** The first generator
of the algebra on three strands sends the link state with the link `1`–`2` to the link state with
the link `0`–`1`, as the first generator on four strands does; it does not multiply it by the
loop value, as the second generator does. -/
theorem gen_smul_of_link_four :
    TL.gen ℚ 2 0 (show 0 + 1 < 3 by decide) • TL.restrict.of ℚ 2 (linkModule.of ℚ 2
        (Finsupp.single (Diagram.cupCap (n := 4) 1 (by decide)).linkState 1)) =
      TL.restrict.of ℚ 2 (linkModule.of ℚ 2
        (Finsupp.single (Diagram.cupCap (n := 4) 0 (by decide)).linkState 1)) := by
  have h1 : ((Diagram.cupCap (n := 4) 1 (by decide)).comp
      (Diagram.cupCap 0 (by decide))).linkState =
      (Diagram.cupCap (n := 4) 0 (by decide)).linkState := by decide
  have h2 : (Diagram.cupCap (n := 4) 1 (by decide)).loops (Diagram.cupCap 0 (by decide)) = 0 := by
    decide
  rw [gen_smul_of, TL.gen_eq, LinkModuleSanity.basis_smul_of_linkState, h1, h2, pow_zero, mul_one]

end Values

end TemperleyLiebB.RestrictionSanity
