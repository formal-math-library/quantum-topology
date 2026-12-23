/-
Tests for the mapping class group of a surface with coloured marked points.
-/
import Canon.Published3.Surface.ColouredMappingClassGroup
import Canon.Lemmas.QuantumRep.BoundaryTwist
import Canon.Lemmas.Surface.MappingClassExamples

/-!
# Tests for `Published3.Surface.colouredMod`

When the set of marked points is finite, a mapping class belongs to the mapping class group of the
coloured surface exactly when all its diffeomorphisms preserve the colours, which is the condition
under which the quantum representation of the coloured surface is defined on the class.  With a
single colour every class belongs to the group, and with pairwise different colours the group is
the pure mapping class group.  The group depends on the colours of the marked points alone, grows
when colours are identified, has finite index, and is carried to that of another colouring by
conjugation.

On the annulus with `n` marked points, evenly spaced on the middle circle, the class of the spin by
one `n`-th of a turn belongs to the group exactly when all marked points have the same colour.  With
two marked points of different colours the group has index two.
-/

noncomputable section

namespace Published3.Surface.ColouredModTest

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S} {C : Type*} {d : S → C}

/-- With finitely many marked points, the class of a diffeomorphism belongs to the group exactly
when the diffeomorphism preserves the colours: isotopic diffeomorphisms permute the marked points in
the same way. -/
theorem mk_mem_iff [T1Space S] (hP : P.Finite) (f : Surface.diffeoGroup o P) :
    (QuotientGroup.mk f : Surface.Mod o P) ∈ colouredMod o P d ↔
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p := by
  refine ⟨?_, fun h => ⟨f, rfl, h⟩⟩
  rintro ⟨g, hg, h⟩ p hp
  rw [← h p hp, Surface.PlaneTranslation.apply_eq_of_smoothIsotopicThrough
    hP.isTotallyDisconnected inf_le_right (Surface.Mod.mk_eq_mk_iff.1 hg) hp]

/-- With finitely many marked points, the group consists of the classes on which the quantum
representation of the coloured surface is defined. -/
theorem mem_iff_preservesColours [T1Space S] (hP : P.Finite) (d : S → ℕ) (φ : Surface.Mod o P) :
    φ ∈ colouredMod o P d ↔ QuantumRep.PreservesColours d φ := by
  constructor
  · rintro ⟨f, rfl, hf⟩
    exact QuantumRep.preservesColours_mk_of_isTotallyDisconnected hP.isTotallyDisconnected f hf
  · intro h
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨f, rfl, h f rfl⟩

/-- When all marked points have the same colour, every mapping class belongs to the group. -/
theorem eq_top_of_forall_eq (h : ∀ p ∈ P, ∀ q ∈ P, d p = d q) : colouredMod o P d = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun φ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact ⟨f, rfl, fun p hp => h _ (QuantumRep.apply_mem_of_mem_diffeoGroup f hp) p hp⟩

/-- Without marked points the group is the whole mapping class group, whatever the map `d` is. -/
theorem eq_top_of_empty (d : S → C) : colouredMod o (∅ : Set S) d = ⊤ :=
  eq_top_of_forall_eq fun _ hp => hp.elim

/-- When the marked points have pairwise different colours, the group is the pure mapping class
group: it consists of the classes of the diffeomorphisms that fix every marked point. -/
theorem mem_iff_pure (hd : InjOn d P) (φ : Surface.Mod o P) :
    φ ∈ colouredMod o P d ↔ ∃ f : Surface.diffeoGroup o P,
      (QuotientGroup.mk f : Surface.Mod o P) = φ ∧ ∀ p ∈ P, (f : S ≃ₜ S) p = p :=
  exists_congr fun f => and_congr_right fun _ => forall₂_congr fun _ hp =>
    ⟨fun h => hd (QuantumRep.apply_mem_of_mem_diffeoGroup f hp) hp h, fun h => congrArg d h⟩

/-- The group depends on the colours of the marked points alone. -/
theorem congr_colours {d' : S → C} (h : ∀ p ∈ P, d p = d' p) :
    colouredMod o P d = colouredMod o P d' := by
  ext φ
  refine exists_congr fun f => and_congr_right fun _ => forall₂_congr fun p hp => ?_
  rw [h p hp, h _ (QuantumRep.apply_mem_of_mem_diffeoGroup f hp)]

/-- The group grows when colours are identified. -/
theorem le_comp {C' : Type*} (g : C → C') : colouredMod o P d ≤ colouredMod o P (g ∘ d) := by
  rintro _ ⟨f, rfl, hf⟩
  exact ⟨f, rfl, fun p hp => congrArg g (hf p hp)⟩

/-- Conjugation by the class of `g` carries the group of the colouring `d` to the group of the
colouring which gives the point `g p` the colour of `p`. -/
theorem conj_mem_iff (g : Surface.diffeoGroup o P) (φ : Surface.Mod o P) :
    (QuotientGroup.mk g : Surface.Mod o P) * φ * (QuotientGroup.mk g)⁻¹ ∈
      colouredMod o P (d ∘ (g : S ≃ₜ S).symm) ↔ φ ∈ colouredMod o P d := by
  have hg : ∀ p ∈ P, (g : S ≃ₜ S).symm p ∈ P := fun p hp =>
    QuantumRep.apply_mem_of_mem_diffeoGroup g⁻¹ hp
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨g⁻¹ * k * g, ?_, fun p hp => ?_⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hk, QuotientGroup.mk_inv]
      group
    · have := h _ (QuantumRep.apply_mem_of_mem_diffeoGroup g hp)
      simpa using this
  · rintro ⟨k, rfl, h⟩
    refine ⟨g * k * g⁻¹, rfl, fun p hp => ?_⟩
    have := h _ (hg p hp)
    simpa [Homeomorph.mul_apply] using this

/-- With finitely many marked points the group has finite index. -/
theorem finiteIndex [T1Space S] (hP : P.Finite) (d : S → C) :
    (colouredMod o P d).FiniteIndex := by
  classical
  have : Finite P := hP
  -- the permutation of the marked points by a diffeomorphism
  let σ : Surface.diffeoGroup o P → P → P := fun f p =>
    ⟨(f : S ≃ₜ S) p, QuantumRep.apply_mem_of_mem_diffeoGroup f p.2⟩
  have hσ : ∀ f g : Surface.diffeoGroup o P, σ f = σ g →
      (QuotientGroup.mk (f⁻¹ * g) : Surface.Mod o P) ∈ colouredMod o P d := by
    intro f g h
    refine ⟨f⁻¹ * g, rfl, fun p hp => congrArg d ?_⟩
    have h1 : (f : S ≃ₜ S) p = (g : S ≃ₜ S) p := congrArg Subtype.val (congrFun h ⟨p, hp⟩)
    change (f : S ≃ₜ S).symm ((g : S ≃ₜ S) p) = p
    rw [← h1, Homeomorph.symm_apply_apply]
  have : Finite (Surface.Mod o P ⧸ colouredMod o P d) := by
    refine Finite.of_injective
      (fun x : Surface.Mod o P ⧸ colouredMod o P d => σ (x.out.out)) fun x y h => ?_
    have h1 := hσ _ _ h
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq',
      QuotientGroup.out_eq'] at h1
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
    exact QuotientGroup.eq.2 h1
  exact Subgroup.finiteIndex_of_finite_quotient

section Annulus

open Surface.AnnulusSpin

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))

/-- The height `1 / 2` of the middle circle of the annulus. -/
def middle : Icc (0 : ℝ) 1 :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The marked points of the annulus are the points `(exp (2π i k / n), 1 / 2)`. -/
theorem exists_eq_of_mem_marked {n : ℕ} (hn : n ≠ 0) {p : Circle × Icc (0 : ℝ) 1}
    (hp : p ∈ marked n) : ∃ k : ℕ, p = (Circle.exp (2 * Real.pi / n) ^ k, middle) := by
  obtain ⟨h1, h2⟩ := hp
  have : NeZero n := ⟨hn⟩
  have h3 : (p.1 : ℂ) ^ n = 1 := by
    rw [← Circle.coe_pow, h1, Circle.coe_one]
  obtain ⟨k, -, hk⟩ := (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one h3
  refine ⟨k, Prod.ext (Circle.ext ?_) (Subtype.ext h2)⟩
  rw [← hk, Circle.coe_pow, Circle.coe_exp]
  congr 2
  push_cast
  ring

/-- The points `(exp (2π i k / n), 1 / 2)` are marked. -/
theorem pow_mem_marked {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (Circle.exp (2 * Real.pi / n) ^ k, middle) ∈ marked n := by
  refine ⟨?_, rfl⟩
  change (Circle.exp (2 * Real.pi / n) ^ k) ^ n = 1
  rw [← pow_mul, mul_comm k n, pow_mul, ← Circle.exp_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Circle.exp_two_pi, one_pow]

/-- The spin by one `n`-th of a turn carries every marked point to the next one. -/
theorem spin_apply_pow {n : ℕ} (k : ℕ) :
    spin (1 / n) (Circle.exp (2 * Real.pi / n) ^ k, middle) =
      (Circle.exp (2 * Real.pi / n) ^ (k + 1), middle) := by
  have h : ((middle : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := rfl
  rw [spin_apply, pow_succ, h, bump_half, mul_one, mul_one_div]

/-- **A rotation of the marked points.**  On the annulus with `n` evenly spaced marked points on the
middle circle, the class of the spin by one `n`-th of a turn belongs to the group exactly when all
marked points have the same colour. -/
theorem mk_spin_mem_iff {n : ℕ} (hn : n ≠ 0) (d : Circle × Icc (0 : ℝ) 1 → C) :
    (QuotientGroup.mk ⟨spin (1 / n), spin_one_div_mem_diffeoGroup o hn⟩ :
      Surface.Mod o (marked n)) ∈ colouredMod o (marked n) d ↔
        ∀ p ∈ marked n, ∀ q ∈ marked n, d p = d q := by
  refine ⟨fun h => ?_, fun h => eq_top_of_forall_eq (o := o) h ▸ Subgroup.mem_top _⟩
  have h1 := (mk_mem_iff (finite_marked hn) _).1 h
  have h2 : ∀ k : ℕ, d (Circle.exp (2 * Real.pi / n) ^ k, middle) = d (1, middle) := by
    intro k
    induction k with
    | zero => rw [pow_zero]
    | succ k ih =>
      rw [← ih, ← h1 _ (pow_mem_marked hn k), ← spin_apply_pow k]
  intro p hp q hq
  obtain ⟨k, rfl⟩ := exists_eq_of_mem_marked hn hp
  obtain ⟨l, rfl⟩ := exists_eq_of_mem_marked hn hq
  rw [h2, h2]

/-- **Two colours.**  On the annulus with the two marked points `(1, 1 / 2)` and `(-1, 1 / 2)` in
different colours the group has index two: the half turn of the middle circle exchanges the marked
points, and every other class either belongs to the group or does so after a half turn. -/
theorem index_eq_two {d : Circle × Icc (0 : ℝ) 1 → C} (hd : InjOn d (marked 2)) :
    (colouredMod o (marked 2) d).index = 2 := by
  have hf := finite_marked two_ne_zero
  have hmem := pow_mem_marked (n := 2) two_ne_zero
  set a := Circle.exp (2 * Real.pi / (2 : ℕ)) with ha
  have hx : ((1 : Circle), middle) ∈ marked 2 := by simpa using hmem 0
  have hy : (a, middle) ∈ marked 2 := by simpa using hmem 1
  have ha2 : a ^ 2 = 1 := hy.1
  have ha1 : a ≠ 1 := by
    intro h
    have h1 := congrArg (fun z : Circle => (z : ℂ)) h
    simp [ha, Circle.coe_exp] at h1
    norm_num [Complex.exp_pi_mul_I] at h1
  have hxy : ((1 : Circle), middle) ≠ (a, middle) := fun h => ha1 (congrArg Prod.fst h).symm
  have hpt : ∀ p ∈ marked 2, p = (1, middle) ∨ p = (a, middle) := by
    intro p hp
    obtain ⟨k, rfl⟩ := exists_eq_of_mem_marked two_ne_zero hp
    rw [← ha]
    obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact Or.inl (by rw [pow_mul, ha2, one_pow])
    · exact Or.inr (by rw [pow_succ, pow_mul, ha2, one_pow, one_mul])
  -- the half turn exchanges the two marked points
  set s : Surface.diffeoGroup o (marked 2) :=
    ⟨spin (1 / (2 : ℕ)), spin_one_div_mem_diffeoGroup o two_ne_zero⟩ with hs
  have hsx : s.1 ((1 : Circle), middle) = (a, middle) := by
    have h := spin_apply_pow (n := 2) 0
    rw [← ha, pow_zero, zero_add, pow_one] at h
    exact h
  have hsy : s.1 (a, middle) = ((1 : Circle), middle) := by
    have h := spin_apply_pow (n := 2) 1
    rw [← ha, pow_one, one_add_one_eq_two, ha2] at h
    exact h
  refine Subgroup.index_eq_two_iff_exists_notMem_and'.2
    ⟨(QuotientGroup.mk s : Surface.Mod o (marked 2)), fun h => ?_, fun b => ?_⟩
  · exact hxy (hd hx hy ((mk_spin_mem_iff o two_ne_zero d).1 h _ hx _ hy))
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    have hgx := QuantumRep.apply_mem_of_mem_diffeoGroup g hx
    have hgy := QuantumRep.apply_mem_of_mem_diffeoGroup g hy
    have hne : g.1 ((1 : Circle), middle) ≠ g.1 (a, middle) :=
      g.1.injective.ne hxy
    rcases hpt _ hgx with h1 | h1
    · have h2 : g.1 (a, middle) = (a, middle) :=
        (hpt _ hgy).resolve_left fun h => hne (h1.trans h.symm)
      refine Or.inr ⟨g, rfl, fun p hp => ?_⟩
      rcases hpt p hp with rfl | rfl
      · rw [h1]
      · rw [h2]
    · have h2 : g.1 (a, middle) = ((1 : Circle), middle) :=
        (hpt _ hgy).resolve_right fun h => hne (h1.trans h.symm)
      refine Or.inl ⟨s * g, rfl, fun p hp => ?_⟩
      rcases hpt p hp with rfl | rfl
      · change d (s.1 (g.1 _)) = _
        rw [h1, hsy]
      · change d (s.1 (g.1 _)) = _
        rw [h2, hsx]

end Annulus

end Published3.Surface.ColouredModTest

end
