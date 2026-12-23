/-
Tests for the isomorphisms that a Belavin–Drinfeld triple induces.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Constant.Sanity
import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Published.BelavinDrinfeld.InducedIsomorphism

/-!
# Tests for the isomorphisms that a Belavin–Drinfeld triple induces

* Property: they are the isomorphisms that carry normalised root vectors of the labels along the
  triple, whence agreement with `LieAlgebra.BelavinDrinfeld.IsTripleIsomorphism` on the extended
  simple roots of a simple complex Lie algebra.
* Example: in `sl₃`, for the triple `α₀ ↦ α₁`, the cyclic permutation of the coordinates.
* Non-example: for the same triple, the reversal of the coordinates.
-/

namespace Published.BelavinDrinfeld.InducedIsomorphismSanity

open LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling LieModule Module

section Steps

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
  {α : ι → V} (T : BelavinDrinfeldTriple B α)

/-- The label `o` leaves the first set of a triple after exactly `n` steps. -/
def Leaves : ℕ → ι → Prop
  | 0, o => o ∉ T.source
  | n + 1, o => ∃ γ : T.source, (γ : ι) = o ∧ Leaves n (T.map γ)

/-- A chain of labels that leaves the first set. -/
theorem leaves_of_chain (k : ℕ) (c : Fin (k + 1) → T.source)
    (hc : ∀ j : Fin k, (T.map (c j.castSucc) : ι) = c j.succ)
    (hk : (T.map (c (Fin.last k)) : ι) ∉ T.source) : Leaves T (k + 1) (c 0) := by
  induction k with
  | zero => exact ⟨c 0, rfl, hk⟩
  | succ k ih =>
    refine ⟨c 0, rfl, ?_⟩
    have := ih (fun j => c j.succ) (fun j => hc j.succ) hk
    rwa [← hc 0] at this

/-- Every label leaves the first set. -/
theorem exists_leaves (o : ι) : ∃ n, Leaves T n o := by
  by_cases h : o ∈ T.source
  · obtain ⟨k, c, h0, hc, hk⟩ := T.nilpotent ⟨o, h⟩
    have := leaves_of_chain T k c hc hk
    rw [h0] at this
    exact ⟨_, this⟩
  · exact ⟨0, h⟩

open Classical in
/-- There is no infinite chain of labels `… ↦ o₂ ↦ o₁ ↦ o₀`. -/
theorem wellFounded_step :
    WellFounded fun a b => ∃ γ : T.source, (γ : ι) = a ∧ (T.map γ : ι) = b := by
  let N (o : ι) : ℕ := Nat.find (exists_leaves T o)
  refine Subrelation.wf (r := InvImage (· < ·) fun o => T.source.sup N - N o) ?_
    (InvImage.wf _ wellFounded_lt)
  rintro a b ⟨γ, rfl, rfl⟩
  have h1 : N γ ≤ T.source.sup N := Finset.le_sup γ.2
  have h2 : N (T.map γ) < N γ := by
    have h := Nat.find_spec (exists_leaves T (γ : ι))
    rcases hn : Nat.find (exists_leaves T (γ : ι)) with - | n
    · rw [hn] at h
      exact absurd γ.2 h
    · rw [hn] at h
      obtain ⟨δ, hδ, h⟩ := h
      obtain rfl := Subtype.ext hδ
      exact (Nat.find_min' _ h).trans_lt (by simp [N, hn])
  simp only [InvImage]
  omega

end Steps

section Killing

variable {K g ι : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] [IsKilling K g] {B : LinearMap.BilinForm K g} {c : K}
  {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [IsTriangularizable K H g] {α : ι → Dual K H}

omit [CharZero K] [IsTriangularizable K H g] in
/-- The element of the Cartan subalgebra that represents a linear form for a multiple of the Killing
form. -/
theorem eq_smul_symm (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y) {φ : Dual K H}
    {t : H} (ht : ∀ h : H, B t h = φ h) : t = c⁻¹ • (cartanEquivDual H).symm φ := by
  rw [eq_inv_smul_iff₀ hc, LinearEquiv.eq_symm_apply]
  ext h
  rw [← ht h, hB, map_smul]
  rfl

/-- For root vectors of `γ` and `-γ` the bracket is the product of their pairing and `t_γ`. -/
theorem lie_eq_smul (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y) (β : Weight K H g)
    {e f : g} (he : e ∈ rootSpace H β) (hf : f ∈ rootSpace H (-β)) :
    ⁅e, f⁆ = B e f • ((c⁻¹ • (cartanEquivDual H).symm β : H) : g) := by
  rw [lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf, hB, SetLike.val_smul,
    smul_smul]
  congr 1
  field_simp

omit [CharZero K] [FiniteDimensional K g] [IsKilling K g] [IsTriangularizable K H g] in
/-- Root spaces of a labelled root lie in the subalgebra of the labels. -/
theorem mem_rootSubalgebra {s : Finset ι} (γ : s) {x : g}
    (hx : x ∈ rootSpace H (α γ) ∨ x ∈ rootSpace H (-α γ)) : x ∈ rootSubalgebra α s := by
  refine LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2 ⟨γ, γ.2, hx.imp ?_ ?_⟩) <;> exact id

/-- Property. An isomorphism that carries normalised root vectors `E γ`, `F γ` of the labels to
`E (T γ)`, `F (T γ)` is induced by the triple. -/
theorem isInducedIsomorphism_of_generators (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y)
    (hα : ∀ o, ∃ β : H.root, α o = (rootSystem H).root β)
    (T : BelavinDrinfeldTriple (H.dualForm B) α)
    (θ : rootSubalgebra α T.source ≃ₗ⁅K⁆ rootSubalgebra α T.target) (E F : ι → g)
    (hEF : ∀ o, E o ∈ rootSpace H (α o) ∧ F o ∈ rootSpace H (-α o) ∧ B (E o) (F o) = 1)
    (hE : ∀ γ : T.source, ∃ h, (θ ⟨E γ, h⟩ : g) = E (T.map γ))
    (hF : ∀ γ : T.source, ∃ h, (θ ⟨F γ, h⟩ : g) = F (T.map γ)) :
    IsInducedIsomorphism T θ := by
  intro γ
  obtain ⟨β, hβ⟩ := hα γ
  obtain ⟨β', hβ'⟩ := hα (T.map γ)
  obtain ⟨hEγ, hE'⟩ := hE γ
  obtain ⟨hFγ, hF'⟩ := hF γ
  have hE0 : E γ ≠ 0 := fun h => by simpa [h] using (hEF γ).2.2
  have hF0 : F γ ≠ 0 := fun h => by simpa [h] using (hEF γ).2.2
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun t t' ht ht' => ?_⟩
  · obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β)
      (by simpa [hβ] using (hEF γ).1) hE0 (by simpa [hβ] using hx)
    have hx' : x = a • ⟨E γ, hEγ⟩ := Subtype.ext ha.symm
    rw [hx', map_smul, SetLike.val_smul, hE']
    exact SMulMemClass.smul_mem a (hEF _).1
  · obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_rootSpace (α := -β.1)
      (by simpa using H.isNonZero_coe_root β)
      (by simpa [hβ] using (hEF γ).2.1) hF0 (by simpa [hβ] using hx)
    have hx' : x = a • ⟨F γ, hFγ⟩ := Subtype.ext ha.symm
    rw [hx', map_smul, SetLike.val_smul, hF']
    exact SMulMemClass.smul_mem a (hEF _).2.1
  · have h1 := lie_eq_smul hc hB β.1 (e := E γ) (f := F γ) (by simpa [hβ] using (hEF γ).1)
      (by simpa [hβ] using (hEF γ).2.1)
    have h2 := lie_eq_smul hc hB β'.1 (e := E (T.map γ)) (f := F (T.map γ))
      (by simpa [hβ'] using (hEF (T.map γ)).1) (by simpa [hβ'] using (hEF (T.map γ)).2.1)
    have e1 : (t : g) = ⁅E γ, F γ⁆ := by
      rw [h1, (hEF _).2.2, one_smul, eq_smul_symm hc hB ht, hβ]
      rfl
    have e2 : (t' : g) = ⁅E (T.map γ), F (T.map γ)⁆ := by
      rw [h2, (hEF _).2.2, one_smul, eq_smul_symm hc hB ht', hβ']
      rfl
    have e3 : (t : g) ∈ rootSubalgebra α T.source := e1 ▸ LieSubalgebra.lie_mem _ hEγ hFγ
    refine ⟨e3, ?_⟩
    have e4 : (⟨t, e3⟩ : rootSubalgebra α T.source) =
        ⁅(⟨E γ, hEγ⟩ : rootSubalgebra α T.source), ⟨F γ, hFγ⟩⁆ := Subtype.ext e1
    rw [e4, LieEquiv.map_lie, LieSubalgebra.coe_bracket, hE', hF', e2]

/-- An automorphism that carries one subalgebra to the other and normalised root vectors of the
labels along the triple restricts to an induced isomorphism. -/
theorem exists_of_aut (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (hα : ∀ o, ∃ β : H.root, α o = (rootSystem H).root β)
    (T : BelavinDrinfeldTriple (H.dualForm B) α) (φ : g ≃ₗ⁅K⁆ g)
    (hmap : (rootSubalgebra α T.source).map φ.toLieHom = rootSubalgebra α T.target) (E F : ι → g)
    (hEF : ∀ o, E o ∈ rootSpace H (α o) ∧ F o ∈ rootSpace H (-α o) ∧ B (E o) (F o) = 1)
    (hφ : ∀ γ : T.source, φ (E γ) = E (T.map γ) ∧ φ (F γ) = F (T.map γ)) :
    ∃ θ : rootSubalgebra α T.source ≃ₗ⁅K⁆ rootSubalgebra α T.target,
      (∀ x, (θ x : g) = φ x) ∧ IsInducedIsomorphism T θ :=
  ⟨LieEquiv.ofSubalgebras _ _ φ hmap, fun _ => rfl,
    isInducedIsomorphism_of_generators hc hB hα T _ E F hEF
      (fun γ => ⟨mem_rootSubalgebra γ (Or.inl (hEF γ).1), (hφ γ).1⟩)
      fun γ => ⟨mem_rootSubalgebra γ (Or.inr (hEF γ).2.1), (hφ γ).2⟩⟩

omit [CharZero K] in
/-- A root vector pairs with some vector of the opposite root to `1`. -/
theorem exists_partner (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y) (β : H.root)
    {e : g} (he : e ∈ rootSpace H β.1) (he0 : e ≠ 0) :
    ∃ f ∈ rootSpace H (-β.1 : H → K), B e f = 1 := by
  obtain ⟨f, hf, h⟩ : ∃ f ∈ rootSpace H (-β.1 : H → K), killingForm K g e f ≠ 0 := by
    contrapose! he0
    simpa using mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K g H he he0
  refine ⟨(c * killingForm K g e f)⁻¹ • f, Submodule.smul_mem _ _ hf, ?_⟩
  rw [map_smul, hB, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero hc h)]

/-- Property. An isomorphism that is induced by a triple carries some normalised root vectors `E γ`,
`F γ` of the labels to `E (T γ)`, `F (T γ)`. -/
theorem exists_generators (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (hα : ∀ o, ∃ β : H.root, α o = (rootSystem H).root β)
    (T : BelavinDrinfeldTriple (H.dualForm B) α)
    (θ : rootSubalgebra α T.source ≃ₗ⁅K⁆ rootSubalgebra α T.target)
    (hθ : IsInducedIsomorphism T θ) : ∃ E F : ι → g,
    (∀ o, E o ∈ rootSpace H (α o) ∧ F o ∈ rootSpace H (-α o) ∧ B (E o) (F o) = 1) ∧
      ∀ γ : T.source, (∃ h, (θ ⟨E γ, h⟩ : g) = E (T.map γ)) ∧
        ∃ h, (θ ⟨F γ, h⟩ : g) = F (T.map γ) := by
  classical
  choose β hβ using hα
  choose x hx hx0 using fun o => (β o).1.exists_ne_zero
  let θ' (z : g) : g := if h : z ∈ rootSubalgebra α T.source then θ ⟨z, h⟩ else 0
  have hθ' {z : g} (h : z ∈ rootSubalgebra α T.source) : θ' z = θ ⟨z, h⟩ := dif_pos h
  -- The root vectors of the labels, along the chains of the triple.
  let hwf := wellFounded_step T
  let E : ι → g := hwf.fix fun o ih =>
    if h : ∃ γ : T.source, (T.map γ : ι) = o then θ' (ih h.choose ⟨_, rfl, h.choose_spec⟩) else x o
  have hfix (o : ι) : E o =
      if h : ∃ γ : T.source, (T.map γ : ι) = o then θ' (E h.choose) else x o := hwf.fix_eq _ o
  have hEmap (γ : T.source) : E (T.map γ) = θ' (E γ) := by
    have h : ∃ δ : T.source, (T.map δ : ι) = T.map γ := ⟨γ, rfl⟩
    have h1 : h.choose = γ := T.map.injective (Subtype.ext h.choose_spec)
    rw [hfix, dif_pos h, h1]
  have hE (o : ι) : E o ∈ rootSpace H (α o) ∧ E o ≠ 0 := by
    induction o using hwf.induction with | _ o ih => ?_
    by_cases h : ∃ γ : T.source, (T.map γ : ι) = o
    · obtain ⟨γ, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih γ ⟨γ, rfl, rfl⟩
      have h3 := mem_rootSubalgebra γ (Or.inl h1)
      rw [hEmap, hθ' h3]
      refine ⟨(hθ γ).1 ⟨E γ, h3⟩ h1, fun h0 => h2 ?_⟩
      have h4 := (map_eq_zero_iff θ θ.injective).1 (Subtype.ext h0)
      exact congrArg Subtype.val h4
    · rw [hfix, dif_neg h]
      exact ⟨by simpa [hβ] using hx o, hx0 o⟩
  choose F hF hEF using fun o => exists_partner hc hB (β o) (by simpa [hβ] using (hE o).1) (hE o).2
  refine ⟨E, F, fun o => ⟨(hE o).1, by simpa [hβ] using hF o, hEF o⟩, fun γ => ⟨?_, ?_⟩⟩
  · have h := mem_rootSubalgebra γ (Or.inl (hE γ).1)
    exact ⟨h, ((hEmap γ).trans (hθ' h)).symm⟩
  · have h1 := mem_rootSubalgebra γ (Or.inl (hE γ).1)
    have h2 : F γ ∈ rootSubalgebra α T.source :=
      mem_rootSubalgebra γ (Or.inr (by simpa [hβ] using hF γ))
    have hF' : (θ ⟨F γ, h2⟩ : g) ∈ rootSpace H (-(β (T.map γ)).1 : H → K) := by
      simpa [hβ] using (hθ γ).2.1 ⟨F γ, h2⟩ (by simpa [hβ] using hF γ)
    refine ⟨h2, ?_⟩
    let τ (o : ι) : H := c⁻¹ • (cartanEquivDual H).symm (α o)
    have hτ (o : ι) (h : H) : B (τ o) h = α o h := by
      have h1 : killingForm K g ((cartanEquivDual H).symm (α o) : H) h = α o h :=
        LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_cartan_nondegenerate K g H) _ _
      rw [hB, SetLike.val_smul, map_smul, LinearMap.smul_apply, h1, smul_eq_mul,
        mul_inv_cancel_left₀ hc]
    obtain ⟨h3, h4⟩ := (hθ γ).2.2 (τ γ) (τ (T.map γ)) (hτ γ) (hτ (T.map γ))
    have h5 : ⁅E γ, F γ⁆ = (τ γ : g) := by
      rw [lie_eq_smul hc hB (β γ).1 (by simpa [hβ] using (hE γ).1) (hF γ), hEF, one_smul]
      simp [τ, hβ]
    have h6 : ⁅E (T.map γ), (θ ⟨F γ, h2⟩ : g)⁆ = (τ (T.map γ) : g) := by
      rw [hEmap, hθ' h1, ← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie, ← h4]
      exact congrArg (fun z => (θ z : g)) (Subtype.ext h5)
    have h7 : (τ (T.map γ) : g) ≠ 0 := fun h => by
      have h8 : (cartanEquivDual H).symm (α (T.map γ)) = 0 :=
        (smul_eq_zero.1 (Subtype.ext h)).resolve_left (inv_ne_zero hc)
      rw [LinearEquiv.map_eq_zero_iff, hβ] at h8
      exact (rootSystem H).ne_zero _ h8
    have h8 : B (E (T.map γ)) (θ ⟨F γ, h2⟩) = 1 := by
      have h9 := lie_eq_smul hc hB (β (T.map γ)).1 (by simpa [hβ] using (hE (T.map γ)).1) hF'
      rw [h6, show (c⁻¹ • (cartanEquivDual H).symm (β (T.map γ)).1.toLinear : H) = τ (T.map γ) by
        simp [τ, hβ]] at h9
      exact smul_left_injective K h7 (by simpa using h9.symm)
    obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_rootSpace (α := -(β (T.map γ)).1)
      (by simpa using H.isNonZero_coe_root (β (T.map γ))) (by simpa using hF')
      (fun h => by simp [h] at h8) (by simpa using hF (T.map γ))
    have h9 := hEF (T.map γ)
    rw [← ha, map_smul, h8, smul_eq_mul, mul_one] at h9
    rw [← ha, h9, one_smul]

end Killing

section Agreement

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  {b : (rootSystem H).Base}

/-- Agreement. For a triple on the extended diagram of a simple complex Lie algebra the induced
isomorphisms are those that carry normalised generators of the labels to each other. -/
theorem isInducedIsomorphism_iff (hB : B.Nondegenerate) (hinv : B.lieInvariant g) {θ : H.root}
    {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
    (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) :
    IsInducedIsomorphism T ϑ ↔ ∃ E F, IsTripleIsomorphism T E F ϑ := by
  obtain ⟨c, hc, hBc⟩ := IsSimple.exists_eq_mul_killingForm hB hinv
  have hα (o : Option b.support) : ∃ β : H.root,
      extendedSimpleRoot b θ hθ o = (rootSystem H).root β := by
    cases o with
    | none =>
      exact ⟨⟨-θ.1, by simpa using H.isNonZero_coe_root θ⟩, by simp [extendedSimpleRoot]⟩
    | some γ => exact ⟨γ.1, rfl⟩
  constructor
  · intro h
    obtain ⟨E, F, h1, h2⟩ := exists_generators hc hBc hα T ϑ h
    exact ⟨E, F, hB, hinv, h1, h2⟩
  · rintro ⟨E, F, -, -, h1, h2⟩
    exact isInducedIsomorphism_of_generators hc hBc hα T ϑ E F h1 (fun γ => (h2 γ).1)
      fun γ => (h2 γ).2

end Agreement

section Example

open LieAlgebra.BelavinDrinfeld.ConstantSanity Sl3Chevalley

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Chevalley generators of `sl₃` are normalised root vectors of the simple roots. -/
theorem generators_values (k : Fin 2) :
    basis.e k ∈ rootSpace cartan (α (lab k)) ∧ basis.f k ∈ rootSpace cartan (-α (lab k)) ∧
      traceForm (basis.e k) (basis.f k) = 1 :=
  ⟨(mem_rootSpace_iff k _).1.2 ⟨1, (one_smul _ _).symm⟩,
    (mem_rootSpace_iff k _).2.2 ⟨1, (one_smul _ _).symm⟩,
    (isSymm_traceForm.eq _ _).trans (traceForm_f_e k)⟩

/-- An automorphism that carries the generators of `α₀` to those of `α₁` carries the subalgebra of
`α₀` to that of `α₁`. -/
theorem map_rootSubalgebra (φ : g₃ ≃ₗ⁅ℚ⁆ g₃)
    (h : ({φ (basis.e 0), φ (basis.f 0)} : Set g₃) = {basis.e 1, basis.f 1}) :
    (rootSubalgebra α triple.source).map φ.toLieHom = rootSubalgebra α triple.target := by
  change (rootSubalgebra α {γ₀}).map _ = rootSubalgebra α {γ₁}
  rewrite [rootSubalgebra_singleton, rootSubalgebra_singleton, LieSubalgebra.map_lieSpan,
    Set.image_pair]
  exact congrArg (LieSubalgebra.lieSpan ℚ g₃) h

/-- The cyclic permutation of the coordinates restricts to an induced isomorphism. -/
theorem exists_eq_cyc : ∃ θ : rootSubalgebra α triple.source ≃ₗ⁅ℚ⁆ rootSubalgebra α triple.target,
    (∀ x, (θ x : g₃) = cyc x) ∧ IsInducedIsomorphism triple θ := by
  have hB (x y : g₃) : traceForm x y = 1 / 6 * killingForm ℚ g₃ x y := by
    rw [SlTrace.killingForm_sl, traceForm_apply]
    push_cast
    ring
  have hα (o : basis.base.support) : ∃ β : cartan.root, α o = (rootSystem cartan).root β :=
    ⟨o.1, rfl⟩
  have hEF (o : basis.base.support) : basis.e (lab.symm o) ∈ rootSpace cartan (α o) ∧
      basis.f (lab.symm o) ∈ rootSpace cartan (-α o) ∧
        traceForm (basis.e (lab.symm o)) (basis.f (lab.symm o)) = 1 := by
    have h := generators_values (lab.symm o)
    have h1 : α (lab (lab.symm o)) = α o := congrArg α (lab.apply_symm_apply o)
    exact ⟨h1 ▸ h.1, h1 ▸ h.2.1, h.2.2⟩
  have hφ (γ : triple.source) :
      cyc (basis.e (lab.symm γ)) = basis.e (lab.symm (triple.map γ)) ∧
        cyc (basis.f (lab.symm γ)) = basis.f (lab.symm (triple.map γ)) := by
    have h1 : lab.symm (γ : basis.base.support) = 0 :=
      (congrArg lab.symm (Finset.mem_singleton.1 γ.2)).trans (lab.symm_apply_apply 0)
    have h2 : lab.symm (triple.map γ : basis.base.support) = 1 := lab.symm_apply_apply 1
    exact ⟨(congrArg (cyc <| basis.e ·) h1).trans (cyc_values.1.trans (congrArg basis.e h2.symm)),
      (congrArg (cyc <| basis.f ·) h1).trans (cyc_values.2.trans (congrArg basis.f h2.symm))⟩
  exact exists_of_aut (g := g₃) (B := traceForm) (c := 1 / 6) (H := cartan) (α := α)
    (by norm_num) hB hα triple cyc (map_rootSubalgebra cyc (by rw [cyc_values.1, cyc_values.2]))
    (fun o => basis.e (lab.symm o)) (fun o => basis.f (lab.symm o)) hEF hφ

/-- Example. In `sl₃` there is a triple `α₀ ↦ α₁`, and the cyclic permutation of the coordinates
restricts to an isomorphism that it induces. -/
theorem exists_isInducedIsomorphism :
    ∃ (T : BelavinDrinfeldTriple (cartan.dualForm traceForm) (simpleRoot basis.base))
      (θ : rootSubalgebra (simpleRoot basis.base) T.source ≃ₗ⁅ℚ⁆
        rootSubalgebra (simpleRoot basis.base) T.target),
      T.source = {basis.baseSupportEquiv 0} ∧ T.target = {basis.baseSupportEquiv 1} ∧
        (∀ x i j, (θ x).1.1 i j = x.1.1 (i - 1) (j - 1)) ∧ IsInducedIsomorphism T θ :=
  exists_eq_cyc.elim fun θ h => ⟨triple, θ, rfl, rfl,
    fun x i j => congrArg (fun y : g₃ => y.1 i j) (h.1 x), h.2⟩

/-- The reversal of the coordinates as an automorphism of `sl₃`. -/
def rev : g₃ ≃ₗ⁅ℚ⁆ g₃ :=
  LieEquiv.ofSubalgebras _ _ (Matrix.reindexLieEquiv Fin.revPerm) <| by
    have h (y : Matrix (Fin 3) (Fin 3) ℚ) :
        (Matrix.reindexLieEquiv Fin.revPerm y).trace = y.trace :=
      Equiv.sum_comp Fin.revPerm.symm y.diag
    ext x
    refine ⟨?_, fun hx => ⟨_, ?_, (Matrix.reindexLieEquiv Fin.revPerm).apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (h y).trans hy
    · exact (h _).trans hx

/-- The reversal carries the raising generator of `α₀` to the lowering one of `α₁`. -/
theorem rev_values : rev (basis.e 0) = basis.f 1 ∧ rev (basis.f 0) = basis.e 1 := by
  constructor <;> refine Subtype.ext ?_ <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

/-- Non-example. The reversal of the coordinates restricts to an isomorphism of the same two
subalgebras that the triple does not induce: it carries the root space of `α₀` to that of `-α₁`. -/
theorem exists_not_isInducedIsomorphism :
    ∃ θ : rootSubalgebra α triple.source ≃ₗ⁅ℚ⁆ rootSubalgebra α triple.target,
      (∀ x, (θ x : g₃) = rev x) ∧ ¬IsInducedIsomorphism triple θ := by
  have hmap := map_rootSubalgebra rev (by rw [rev_values.1, rev_values.2, Set.pair_comm])
  refine ⟨LieEquiv.ofSubalgebras _ _ rev hmap, fun _ => rfl, fun h => ?_⟩
  have h1 := (h ⟨γ₀, Finset.mem_singleton_self _⟩).1 ⟨basis.e 0, rootSubalgebra_mem.1⟩
    (generators_values 0).1
  obtain ⟨c, hc⟩ := (mem_rootSpace_iff 1 _).1.1 h1
  have h2 := congrArg (fun x : g₃ => x.1 2 1) (rev_values.1.symm.trans hc)
  simp [basis, Sl3Chevalley.e, Sl3Chevalley.f, SpecialLinear.val_single] at h2

end Example

end Published.BelavinDrinfeld.InducedIsomorphismSanity
