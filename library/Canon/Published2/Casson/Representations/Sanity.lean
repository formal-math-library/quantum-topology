/-
Tests for the representation spaces of a Heegaard splitting before the quotient by conjugation.
-/
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.LocusMap
import Canon.Lemmas.SU2Rep.Sheets
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.Lemmas.SU2Rep.TraceChart
import Canon.Published2.Casson.Representations

/-!
# Tests for the representation spaces before conjugation

The space of a surface of genus `g` is compared with the irreducible representations of its group,
as a set, as a topological space and after the quotient by conjugation; it is empty in genus at
most one, and quaternion units give a point of it in genus two.  The image of a handlebody is
compared with the representations that extend to the handlebody, and it is computed for the
standard splittings of the 3-sphere and of the connected sum of copies of `S¹ × S²`.
-/

namespace Published2.Casson.RepresentationsSanity

open Matrix

/-- The values of a representation on two families of elements of the group. -/
def values {Γ : Type*} [Group Γ] {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (Fin g → specialUnitaryGroup (Fin 2) ℂ) × (Fin g → specialUnitaryGroup (Fin 2) ℂ) :=
  (fun i => ρ (a i), fun i => ρ (b i))

section Surface

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- A representation composed with the presentation of the group. -/
theorem comp_lift (a b : Fin g → Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    ρ.comp (FreeGroup.lift (Sum.elim a b)) =
      FreeGroup.lift (Sum.elim (values a b ρ).1 (values a b ρ).2) := by
  ext1 k
  rcases k with k | k <;> simp [values]

/-- A representation of a group with standard generators is irreducible when its values on the
generators have no common invariant line. -/
theorem isIrreducible_lift_iff (hab : SU2Rep.IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    SU2Rep.IsIrreducible (FreeGroup.lift (Sum.elim (values a b ρ).1 (values a b ρ).2)) ↔
      SU2Rep.IsIrreducible ρ := by
  rw [← comp_lift]
  refine forall_congr' fun W => imp_congr_left ⟨fun h γ => ?_, fun h w => h _⟩
  obtain ⟨w, rfl⟩ := hab.1 γ
  exact h w

/-- Property. For every group with standard generators, in particular for the fundamental group of
a closed oriented surface of genus `g`, the irreducible representations correspond to the points
of the space by their values on the generators. -/
theorem bijOn_values (hab : SU2Rep.IsStandardGenerators a b) :
    Set.BijOn (values a b) {ρ | SU2Rep.IsIrreducible ρ} (surfaceRepresentations g) := by
  refine ⟨fun ρ hρ => ⟨?_, (isIrreducible_lift_iff hab ρ).2 hρ⟩, fun ρ _ σ _ h => ?_,
    fun u hu => ?_⟩
  · have h := congrArg ρ hab.commutatorProd_eq_one
    rwa [SU2Rep.map_commutatorProd, map_one] at h
  · refine hab.hom_ext fun k => ?_
    rcases k with k | k
    · exact congrFun (congrArg Prod.fst h) k
    · exact congrFun (congrArg Prod.snd h) k
  · obtain ⟨ρ, hρ⟩ := hab.exists_hom (Sum.elim u.1 u.2)
      ((SU2Rep.lift_commutatorProd u.1 u.2 g).trans hu.1)
    have hv : values a b ρ = u := Prod.ext
      (funext fun i => by simpa [values] using hρ (FreeGroup.of (Sum.inl i)))
      (funext fun i => by simpa [values] using hρ (FreeGroup.of (Sum.inr i)))
    exact ⟨ρ, (isIrreducible_lift_iff hab ρ).1 (by rw [hv]; exact hu.2), hv⟩

/-- Property. The correspondence is a homeomorphism onto the space: representations converge as
soon as their values on the standard generators do. -/
theorem isInducing_values (hab : SU2Rep.IsStandardGenerators a b) :
    @Topology.IsInducing _ _ (SU2Rep.homTopology Γ) _ (values a b) := by
  let _ := SU2Rep.homTopology Γ
  refine ⟨le_antisymm (continuous_iff_le_induced.1 ?_) (le_iInf fun γ => ?_)⟩
  · exact (continuous_pi fun i => SU2Rep.continuous_hom_apply _).prodMk
      (continuous_pi fun i => SU2Rep.continuous_hom_apply _)
  · let _ := TopologicalSpace.induced (values a b) inferInstance
    refine continuous_iff_le_induced.1 ?_
    have hv : Continuous (values a b) := continuous_induced_dom
    obtain ⟨w, rfl⟩ := hab.1 γ
    induction w using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of k =>
      rcases k with k | k
      · simpa [Function.comp_def, values] using
          (continuous_apply k).comp (continuous_fst.comp hv)
      · simpa [Function.comp_def, values] using
          (continuous_apply k).comp (continuous_snd.comp hv)
    | inv_of k h =>
      simp only [map_inv]
      exact continuous_induced_rng.2 (continuous_star.comp (continuous_subtype_val.comp h))
    | mul x y hx hy =>
      simp only [map_mul]
      exact hx.mul hy

/-- Link. The classes of the points of the space, up to conjugation, are the points of the
irreducible locus of the representation space of the surface. -/
theorem irreducibleLocus_eq (hab : SU2Rep.IsStandardGenerators a b) :
    SU2Rep.irreducibleLocus Γ =
      {x | ∃ ρ, SU2Rep.RepSpace.mk ρ = x ∧ values a b ρ ∈ surfaceRepresentations g} := by
  ext x
  refine exists_congr fun ρ => and_congr_right fun _ => ⟨fun h => (bijOn_values hab).mapsTo h,
    fun h => (isIrreducible_lift_iff hab ρ).1 h.2⟩

/-- Link. Two points of the space have the same class when one is the conjugate of the other by a
matrix of `SU(2)`. -/
theorem mk_eq_mk_iff (hab : SU2Rep.IsStandardGenerators a b)
    (ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    SU2Rep.RepSpace.mk ρ = SU2Rep.RepSpace.mk σ ↔
      ∃ k : specialUnitaryGroup (Fin 2) ℂ, (∀ i, k * (values a b ρ).1 i * k⁻¹ = (values a b σ).1 i) ∧
        ∀ i, k * (values a b ρ).2 i * k⁻¹ = (values a b σ).2 i := by
  refine Quotient.eq.trans (exists_congr fun k => ⟨?_, fun h => hab.hom_ext ?_⟩)
  · rintro rfl
    exact ⟨fun i => rfl, fun i => rfl⟩
  · rintro (i | i)
    · exact h.1 i
    · exact h.2 i

end Surface

/-- Value. There is no irreducible representation in genus at most one. -/
theorem surfaceRepresentations_of_le_one {g : ℕ} (hg : g ≤ 1) : surfaceRepresentations g = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu => ?_
  have hab := SU2Rep.isStandardGenerators_surface (g := g)
  obtain ⟨ρ, hρ, -⟩ := (bijOn_values hab).surjOn hu
  obtain ⟨γ, δ, h⟩ := (SU2Rep.forall_invariant_iff_exists_not_commute ρ).1 hρ
  rw [← map_mul, ← map_mul, hab.mul_comm_of_le_one hg] at h
  exact h rfl

/-- Property. A point of the space is irreducible because two of its matrices do not commute. -/
theorem exists_not_commute {g : ℕ} {u} (hu : u ∈ surfaceRepresentations g) :
    ∃ k l, Sum.elim u.1 u.2 k * Sum.elim u.1 u.2 l ≠ Sum.elim u.1 u.2 l * Sum.elim u.1 u.2 k := by
  have hab := SU2Rep.isStandardGenerators_surface (g := g)
  obtain ⟨ρ, hρ, rfl⟩ := (bijOn_values hab).surjOn hu
  obtain ⟨k, l, h⟩ := hab.exists_not_commute hρ
  exact ⟨k, l, by rcases k with k | k <;> rcases l with l | l <;> exact h⟩

/-- Example. In genus two the matrices `x, y` and `y, x` satisfy the relation, and they are a
point of the space exactly when they do not commute. -/
theorem swap_mem_iff (x y : specialUnitaryGroup (Fin 2) ℂ) :
    (![x, y], ![y, x]) ∈ surfaceRepresentations 2 ↔ x * y ≠ y * x := by
  constructor
  · rintro hu h
    obtain ⟨k, l, hne⟩ := exists_not_commute hu
    apply hne
    rcases k with k | k <;> rcases l with l | l <;> fin_cases k <;> fin_cases l <;> simp [h]
  · intro h
    refine ⟨by simp [SU2Rep.commutatorProd, mul_assoc], ?_⟩
    refine (SU2Rep.forall_invariant_iff_exists_not_commute _).2
      ⟨FreeGroup.of (Sum.inl 0), FreeGroup.of (Sum.inl 1), by simpa using h⟩

/-- Example. The quaternion units `i, j` and `j, i` are a representation of the group of the
surface of genus two. -/
theorem quaternion_mem :
    (![SU2Rep.su2Mk Complex.I 0 (by simp), SU2Rep.su2Mk 0 1 (by simp)],
      ![SU2Rep.su2Mk 0 1 (by simp), SU2Rep.su2Mk Complex.I 0 (by simp)]) ∈
        surfaceRepresentations 2 := by
  refine (swap_mem_iff _ _).2 fun h => ?_
  have h1 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h
  simp [SU2Rep.su2Mk] at h1
  exact Complex.I_ne_zero (by linear_combination h1 / 2)

/-- Example. With the identity for the first generator of each pair the relation holds, and the
matrices for the second generators alone decide on irreducibility. -/
theorem one_left_mem_iff {g : ℕ} (B : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    (fun _ => 1, B) ∈ surfaceRepresentations g ↔ SU2Rep.IsIrreducible (FreeGroup.lift B) := by
  constructor
  · intro hu
    obtain ⟨k, l, hne⟩ := exists_not_commute hu
    refine (SU2Rep.forall_invariant_iff_exists_not_commute _).2 ?_
    rcases k with k | k <;> rcases l with l | l <;> simp at hne
    exact ⟨FreeGroup.of k, FreeGroup.of l, by simpa using hne⟩
  · intro h
    refine ⟨SU2Rep.commutatorProd_eq_one_of_commute _ _ (by simp) g, ?_⟩
    refine SU2Rep.isIrreducible_of_comp (FreeGroup.map Sum.inr) _ ?_
    convert h
    ext1 i
    simp

/-- Non-example. Two matrices on the first handle and the identity on the second are never a point
of the space: the relation makes the two matrices commute. -/
theorem one_handle_notMem (x y : specialUnitaryGroup (Fin 2) ℂ) :
    (![x, 1], ![y, 1]) ∉ surfaceRepresentations 2 := by
  intro hu
  have h : x * y = y * x := by
    have h1 := hu.1
    simp only [SU2Rep.commutatorProd, List.ofFn_succ, List.ofFn_zero] at h1
    simpa [mul_inv_eq_iff_eq_mul] using h1
  obtain ⟨k, l, hne⟩ := exists_not_commute hu
  apply hne
  rcases k with k | k <;> rcases l with l | l <;> fin_cases k <;> fin_cases l <;> simp [h]

/-- Property. Only the matrices `1` and `-1` fix a point of the space under conjugation. -/
theorem eq_one_or_eq_neg_one {g : ℕ} {u} (hu : u ∈ surfaceRepresentations g)
    {k : specialUnitaryGroup (Fin 2) ℂ} (h₁ : ∀ i, k * u.1 i * k⁻¹ = u.1 i)
    (h₂ : ∀ i, k * u.2 i * k⁻¹ = u.2 i) : k.1 = 1 ∨ k.1 = -1 := by
  have hab := SU2Rep.isStandardGenerators_surface (g := g)
  obtain ⟨ρ, hρ, rfl⟩ := (bijOn_values hab).surjOn hu
  refine (SU2Rep.forall_conj_eq_iff_exists_not_commute ρ).2
    ((SU2Rep.forall_invariant_iff_exists_not_commute ρ).1 hρ) k fun γ => ?_
  have h : (MulAut.conj k).toMonoidHom.comp ρ = ρ := hab.hom_ext fun i => by
    rcases i with i | i
    · exact h₁ i
    · exact h₂ i
  exact DFunLike.congr_fun h γ

section Handlebody

variable {Γ F : Type*} [Group Γ] [Group F] {g : ℕ} {a b : Fin g → Γ}

/-- Property. When the group of the surface maps onto that of the handlebody, the image lies in
the representation space of the surface. -/
theorem handlebodyImage_subset (hab : SU2Rep.IsStandardGenerators a b) {j : Γ →* F}
    (hj : Function.Surjective j) :
    handlebodyImage (fun i => j (a i)) (fun i => j (b i)) ⊆ surfaceRepresentations g := by
  rintro _ ⟨ρ, hρ, rfl⟩
  refine (bijOn_values hab).mapsTo (x := ρ.comp j) fun W hW => hρ W fun γ => ?_
  obtain ⟨δ, rfl⟩ := hj γ
  exact hW δ

/-- Property. An irreducible representation of the surface comes from the handlebody exactly when
it is trivial on every loop of the surface that bounds in the handlebody. -/
theorem values_mem_handlebodyImage_iff (hab : SU2Rep.IsStandardGenerators a b) {j : Γ →* F}
    (hj : Function.Surjective j) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : SU2Rep.IsIrreducible ρ) :
    values a b ρ ∈ handlebodyImage (fun i => j (a i)) (fun i => j (b i)) ↔ j.ker ≤ ρ.ker := by
  constructor
  · rintro ⟨σ, -, hσ⟩ γ hγ
    have h : σ.comp j = ρ := hab.hom_ext fun i => by
      rcases i with i | i
      · exact congrFun (congrArg Prod.fst hσ) i
      · exact congrFun (congrArg Prod.snd hσ) i
    rw [MonoidHom.mem_ker, ← h, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hγ, map_one]
  · intro h
    have hs : ∀ γ, j.liftOfSurjective hj ⟨ρ, h⟩ (j γ) = ρ γ := fun γ =>
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ γ
    refine ⟨j.liftOfSurjective hj ⟨ρ, h⟩, fun W hW => hρ W fun γ => ?_,
      Prod.ext (funext fun i => hs _) (funext fun i => hs _)⟩
    rw [← hs]
    exact hW _

/-- Property. The images of the two handlebodies of a splitting have in common the irreducible
representations of the surface that are trivial on all loops that bound in one of the two
handlebodies: those of the fundamental group of the 3-manifold. -/
theorem values_mem_inter_iff {F' : Type*} [Group F'] (hab : SU2Rep.IsStandardGenerators a b)
    {j : Γ →* F} {j' : Γ →* F'} (hj : Function.Surjective j) (hj' : Function.Surjective j')
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : SU2Rep.IsIrreducible ρ) :
    values a b ρ ∈ handlebodyImage (fun i => j (a i)) (fun i => j (b i)) ∩
        handlebodyImage (fun i => j' (a i)) (fun i => j' (b i)) ↔ j.ker ⊔ j'.ker ≤ ρ.ker := by
  rw [Set.mem_inter_iff, values_mem_handlebodyImage_iff hab hj hρ,
    values_mem_handlebodyImage_iff hab hj' hρ, sup_le_iff]

/-- Link. The class of an irreducible representation of the surface is the restriction of a class
of irreducible representations of the handlebody exactly when the representation lies in the
image. -/
theorem exists_isRestriction_iff (hab : SU2Rep.IsStandardGenerators a b) (j : Γ →* F)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} :
    (∃ y ∈ SU2Rep.irreducibleLocus F, SU2Rep.RepSpace.IsRestriction j y (SU2Rep.RepSpace.mk ρ)) ↔
      values a b ρ ∈ handlebodyImage (fun i => j (a i)) (fun i => j (b i)) := by
  constructor
  · rintro ⟨_, ⟨σ, rfl, hσ⟩, h⟩
    obtain ⟨k, rfl⟩ := Quotient.exact (SU2Rep.eq_mk_of_isRestriction h).symm
    obtain ⟨γ, δ, hne⟩ := (SU2Rep.forall_invariant_iff_exists_not_commute σ).1 hσ
    refine ⟨SU2Rep.conj k σ, (SU2Rep.forall_invariant_iff_exists_not_commute _).2
      ⟨γ, δ, fun h => hne ((MulAut.conj k).injective ?_)⟩, rfl⟩
    simpa [SU2Rep.conj] using h
  · rintro ⟨σ, hσ, h⟩
    have h' : σ.comp j = ρ := hab.hom_ext fun i => by
      rcases i with i | i
      · exact congrFun (congrArg Prod.fst h) i
      · exact congrFun (congrArg Prod.snd h) i
    exact ⟨_, ⟨σ, rfl, hσ⟩, σ, rfl, by rw [h']⟩

end Handlebody

/-- Example. In the standard handlebody the first generators of each pair are free generators and
the second ones bound discs: its image consists of the families `(A, 1)` with `A` irreducible. -/
theorem mem_handlebodyImage_standard_iff {g : ℕ} {u} :
    u ∈ handlebodyImage (g := g) FreeGroup.of (fun _ => 1) ↔
      SU2Rep.IsIrreducible (FreeGroup.lift u.1) ∧ u.2 = fun _ => 1 := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨?_, funext fun i => map_one ρ⟩
    convert (show SU2Rep.IsIrreducible ρ from hρ)
    ext1 i
    simp
  · rintro ⟨h, h'⟩
    exact ⟨_, h, Prod.ext (funext fun i => by simp) (h' ▸ funext fun i => by simp)⟩

/-- Example. The two handlebodies of the standard splitting of the 3-sphere have no irreducible
representation in common. -/
theorem inter_sphere_eq_empty (g : ℕ) :
    handlebodyImage (g := g) FreeGroup.of (fun _ => 1) ∩
      handlebodyImage (fun _ => 1) FreeGroup.of = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨h, -⟩ := mem_handlebodyImage_standard_iff.1 hu.1
  obtain ⟨ρ, -, h'⟩ := hu.2
  have h1 : FreeGroup.lift u.1 = 1 := by
    ext1 i
    rw [← h']
    simp
  obtain ⟨γ, δ, hne⟩ := (SU2Rep.forall_invariant_iff_exists_not_commute _).1 h
  simp [h1] at hne

/-- Example. For the splitting of the connected sum of two copies of `S¹ × S²` the two images
agree, and they contain the quaternion units `i, j`. -/
theorem quaternion_mem_handlebodyImage :
    (![SU2Rep.su2Mk Complex.I 0 (by simp), SU2Rep.su2Mk 0 1 (by simp)], fun _ => 1) ∈
      handlebodyImage (g := 2) FreeGroup.of (fun _ => 1) := by
  refine mem_handlebodyImage_standard_iff.2
    ⟨(SU2Rep.forall_invariant_iff_exists_not_commute _).2 ⟨FreeGroup.of 0, FreeGroup.of 1, ?_⟩, rfl⟩
  intro h
  have h1 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h
  simp [SU2Rep.su2Mk] at h1
  exact Complex.I_ne_zero (by linear_combination h1 / 2)

/-- Non-example. The image of the standard handlebody is not the whole representation space of
the surface of genus two. -/
theorem handlebodyImage_ssubset :
    handlebodyImage (g := 2) FreeGroup.of (fun _ => 1) ≠ surfaceRepresentations 2 := by
  intro h
  have h1 := quaternion_mem
  rw [← h, mem_handlebodyImage_standard_iff] at h1
  have h2 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 0) (congrFun h1.2 0)
  simp [SU2Rep.su2Mk] at h2

end Published2.Casson.RepresentationsSanity
