/-
Tests for the p-complex of the module maps between two p-DG modules.
-/
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Homotopy
import Canon.Published3.PDG.HomComplex

/-!
# Tests for `Published3.PDG.homComplex`

* The homogeneous elements are the degree preserving maps into the shifts of the second module.
* Value: the p-complex of the maps from the algebra `A` to a module `M` is `M`.
* The elements of degree zero and differential zero are the morphisms of p-DG modules, and the
  images of the elements of degree `-(p - 1) δ` under the power `p - 1` of the differential are the
  null-homotopic maps.
* The Leibniz rule for composites, without signs.
-/

namespace Published3.PDG.HomComplexSanity

universe u

/-- The elements of degree `-r` are the maps of `A`-modules from `M` to the shift `N{r}` that
preserve the degrees. -/
theorem exists_mem_grading_iff : ∀ {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {δ : ℤ} {A : PDG.Alg k p δ} (M N : PDG.Mod A) (r : ℤ) (f : M.carrier →ₗ[A.carrier] N.carrier),
    (∃ F ∈ (homComplex M N).grading (-r), F.1 = f) ↔
      ∀ j, ∀ m ∈ M.grading j, f m ∈ (N.shift r).grading j := by
  intro k _ p _ _ δ A M N r f
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact fun j m hm => (sub_eq_add_neg j r ▸ hF j m hm :)
  · intro hf
    have h : f ∈ mapsOfDegree M N (-r) := fun j m hm => sub_eq_add_neg j r ▸ hf j m hm
    exact ⟨⟨f, Submodule.mem_iSup_of_mem _ h⟩, h, rfl⟩

/-- The p-complex of the maps from the algebra `A` to a p-DG module `M` is `M`, by the values of the
maps at `1`. -/
theorem exists_equiv_regular : ∀ {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {δ : ℤ} {A : PDG.Alg k p δ} (M : PDG.Mod A),
    ∃ e : (homComplex (PDG.Mod.regular A) M).carrier ≃ₗ[k] M.carrier,
      (∀ f, e f = f.1 (1 : A.carrier)) ∧
      (∀ i f, f ∈ (homComplex (PDG.Mod.regular A) M).grading i ↔ e f ∈ M.grading i) ∧
      ∀ f, e ((homComplex (PDG.Mod.regular A) M).d f) = M.d (e f) := by
  intro k _ p _ _ δ A M
  have hmem (m : M.carrier) : (LinearMap.toSpanSingleton A.carrier M.carrier m :
      (PDG.Mod.regular A).carrier →ₗ[A.carrier] M.carrier) ∈ gradedHom (PDG.Mod.regular A) M := by
    induction m using M.isInternal.induction_on with
    | zero => rw [LinearMap.toSpanSingleton_zero]; exact zero_mem _
    | add m n hm hn => rw [LinearMap.toSpanSingleton_add]; exact add_mem hm hn
    | mem i m hm =>
      exact le_iSup (mapsOfDegree (PDG.Mod.regular A) M) i fun j a ha => M.smul_mem ha hm
  let e : (homComplex (PDG.Mod.regular A) M).carrier →ₗ[k] M.carrier :=
    { toFun := fun f => f.1 (1 : A.carrier)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Bijective e :=
    ⟨fun f g h => Subtype.ext (LinearMap.ext_ring h), fun m => ⟨⟨_, hmem m⟩, one_smul _ m⟩⟩
  refine ⟨LinearEquiv.ofBijective e he, fun _ => rfl, fun i f => ⟨fun hf => ?_, fun hf => ?_⟩,
    fun f => ?_⟩
  · exact (zero_add i ▸ hf 0 (1 : A.carrier) A.isPDGAlgebra.graded.one_mem :)
  · intro j (a : A.carrier) ha
    have h : f.1 a = a • f.1 (1 : A.carrier) :=
      (congrArg f.1 (mul_one a).symm).trans (f.1.map_smul a (1 : A.carrier))
    exact h ▸ M.smul_mem ha hf
  · have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
    show M.d (f.1 (1 : A.carrier)) - f.1 (A.d 1) = M.d (f.1 (1 : A.carrier))
    rw [h1]
    exact (congrArg (M.d (f.1 (1 : A.carrier)) - ·) (map_zero f.1)).trans (sub_zero _)

/-- The elements of degree zero and differential zero are the morphisms of p-DG modules. -/
theorem mem_grading_zero_and_d_eq_zero_iff : ∀ {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {δ : ℤ} {A : PDG.Alg k p δ} (M N : PDG.Mod A) (f : (homComplex M N).carrier),
    (f ∈ (homComplex M N).grading 0 ∧ (homComplex M N).d f = 0) ↔
      ∃ φ : PDG.Mod.Hom M N, φ.toLinearMap = f.1 := by
  intro k _ p _ _ δ A M N f
  constructor
  · rintro ⟨h₀, h₁⟩
    refine ⟨⟨f.1, fun i m hm => (add_zero i ▸ h₀ i m hm :), fun m => ?_⟩, rfl⟩
    exact (sub_eq_zero.1 (LinearMap.congr_fun (congrArg Subtype.val h₁) m)).symm
  · rintro ⟨φ, hφ⟩
    refine ⟨fun i m hm => ?_, Subtype.ext <| LinearMap.ext fun m => ?_⟩
    · show f.1 m ∈ N.grading (i + 0)
      rw [add_zero, ← hφ]
      exact φ.map_mem i m hm
    · show N.d (f.1 m) - f.1 (M.d m) = 0
      rw [← hφ, φ.map_d, sub_self]

/-- A map is null-homotopic exactly if it is the image of an element of degree `-(p - 1) δ` under
the power `p - 1` of the differential. -/
theorem isNullHomotopic_iff : ∀ {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
    {A : PDG.Alg k p δ} (M N : PDG.Mod A) (f : M.carrier →ₗ[A.carrier] N.carrier),
    PDG.IsNullHomotopic A.carrier f ↔ ∃ h ∈ (homComplex M N).grading (-(((p : ℤ) - 1) * δ)),
      (((homComplex M N).d ^ (p - 1)) h).1 = f := by
  intro k _ p _ _ δ A M N f
  have key : ∀ h : (homComplex M N).carrier, ∀ m, (((homComplex M N).d ^ (p - 1)) h).1 m =
      ∑ i ∈ Finset.range p, (N.d ^ i) (h.1 ((M.d ^ (p - 1 - i)) m)) := by
    intro h m
    have hiter : ∀ j : ℕ, (((homComplex M N).d ^ j) h).1.restrictScalars k =
        (fun g => N.d.comp g - g.comp M.d)^[j] (h.1.restrictScalars k) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
        rfl
    have hsum := PComplex.sum_homotopy_eq_iterate M.d N.d (Fact.out : p.Prime)
      (CharP.cast_eq_zero k p) (h.1.restrictScalars k)
    rw [← hiter] at hsum
    refine (LinearMap.congr_fun hsum m).symm.trans ?_
    rw [LinearMap.sum_apply, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))]
    rfl
  constructor
  · rintro ⟨h, hh, hf⟩
    have h' : h ∈ mapsOfDegree M N (-(((p : ℤ) - 1) * δ)) := fun j m hm =>
      sub_eq_add_neg j _ ▸ hh j m hm
    refine ⟨⟨h, Submodule.mem_iSup_of_mem _ h'⟩, h', LinearMap.ext fun m => ?_⟩
    exact (key _ m).trans (hf m).symm
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h.1, fun j m hm => (sub_eq_add_neg j (((p : ℤ) - 1) * δ)).symm ▸ hh j m hm,
      fun m => key h m⟩

/-- The Leibniz rule: `∂ (g ∘ f) = ∂ g ∘ f + g ∘ ∂ f`. -/
theorem d_comp : ∀ {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
    {A : PDG.Alg k p δ} (L M N : PDG.Mod A) (f : (homComplex L M).carrier)
    (g : (homComplex M N).carrier), ∃ h : (homComplex L N).carrier, h.1 = g.1 ∘ₗ f.1 ∧
      ((homComplex L N).d h).1 =
        ((homComplex M N).d g).1 ∘ₗ f.1 + g.1 ∘ₗ ((homComplex L M).d f).1 := by
  intro k _ p _ _ δ A L M N f g
  have h : g.1 ∘ₗ f.1 ∈ gradedHom L N := by
    refine Submodule.iSup_induction _ (motive := fun g => g ∘ₗ f.1 ∈ gradedHom L N) g.2
      (fun i g hg => ?_) (zero_mem _) fun g g' hg hg' => add_mem hg hg'
    refine Submodule.iSup_induction _ (motive := fun f => g ∘ₗ f ∈ gradedHom L N) f.2
      (fun j f hf => Submodule.mem_iSup_of_mem (j + i) fun l x hx => ?_)
      (by rw [LinearMap.comp_zero]; exact zero_mem _)
      fun f f' hf hf' => by rw [LinearMap.comp_add]; exact add_mem hf hf'
    exact (add_assoc l j i ▸ hg _ _ (hf l x hx) :)
  refine ⟨⟨_, h⟩, rfl, LinearMap.ext fun x => ?_⟩
  show N.d (g.1 (f.1 x)) - g.1 (f.1 (L.d x)) =
    N.d (g.1 (f.1 x)) - g.1 (M.d (f.1 x)) + g.1 (M.d (f.1 x) - f.1 (L.d x))
  rw [map_sub, sub_add_sub_cancel]

end Published3.PDG.HomComplexSanity
