/-
Tests for symmetric mapping class groups.
-/
import Canon.Surface.SymmetricMappingClass
import Canon.Lemmas.Surface.HomeoModExamples
import Canon.Lemmas.Surface.SymmetricMappingClass
import Canon.Lemmas.Topology.OrbitMap
import Canon.Lemmas.Topology.OrbitSpaceMap

/-!
# Tests for `Surface.symmetricMod`

* For a surjection `p` the definition is the source's: a symmetric homeomorphism carries each
  `p⁻¹(x)` to some `p⁻¹(y)`, equivalently it descends to a bijection of `X`; membership of a class
  depends on no choice of representative.
* For an injective and for a constant `p` every class is symmetric; for a cyclic cover the deck
  class is, and for a double cover the symmetric classes are those with a representative
  commuting with the deck transformation.
* On the sphere with six marked points on the axes, for the branched double cover of the half turn
  about the third axis some non-trivial class is symmetric and a quarter turn about the second
  axis is not.  For the fourfold cover of a quarter turn a symmetric class need not commute with
  the deck class.  For a double cover whose deck transformation does not keep the marked points
  there still is a non-trivial symmetric class.
-/

namespace Surface

open scoped Manifold ContDiff

namespace SymmetricSanity

section Symmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S} {P : Set S} {X : Type*} {p : S → X}

/-- The source's words: for a surjection, the symmetric classes are those of the homeomorphisms
that carry each fibre to a fibre. -/
theorem mem_symmetricMod_iff_image_fibre (hp : Function.Surjective p) (c : HomeoMod o P) :
    c ∈ symmetricMod o P p ↔ ∃ f : homeoGroup o P,
      (∀ x : X, ∃ y : X, (f : S ≃ₜ S) '' (p ⁻¹' {x}) = p ⁻¹' {y}) ∧ QuotientGroup.mk f = c := by
  refine Subgroup.mem_map.trans (exists_congr fun f => and_congr ⟨fun h x => ?_, fun h a b => ?_⟩
    Iff.rfl)
  · obtain ⟨a, rfl⟩ := hp x
    refine ⟨p ((f : S ≃ₜ S) a), ?_⟩
    ext z
    obtain ⟨b, rfl⟩ := (f : S ≃ₜ S).surjective z
    rw [(f : S ≃ₜ S).injective.mem_set_image]
    exact (h b a).symm
  · obtain ⟨y, hy⟩ := h (p a)
    have ha : p ((f : S ≃ₜ S) a) = y := hy.le ⟨a, rfl, rfl⟩
    constructor
    · intro hab
      obtain ⟨d, hd, hdb⟩ := hy.ge (show (f : S ≃ₜ S) b ∈ p ⁻¹' {y} from hab.symm.trans ha)
      rw [← (f : S ≃ₜ S).injective hdb]
      exact hd.symm
    · intro hab
      have hb : p ((f : S ≃ₜ S) b) = y := hy.le ⟨b, hab.symm, rfl⟩
      exact ha.trans hb.symm

/-- For a surjection, the symmetric classes are those of the lifts of bijections of `X`. -/
theorem mem_symmetricMod_iff_descends (hp : Function.Surjective p) (c : HomeoMod o P) :
    c ∈ symmetricMod o P p ↔ ∃ f : homeoGroup o P,
      (∃ h : X ≃ X, ∀ a, h (p a) = p ((f : S ≃ₜ S) a)) ∧ QuotientGroup.mk f = c := by
  refine Subgroup.mem_map.trans (exists_congr fun f => and_congr ⟨fun h => ?_, fun h a b => ?_⟩
    Iff.rfl)
  · choose s hs using hp
    have h0 : ∀ a, p ((f : S ≃ₜ S) (s (p a))) = p ((f : S ≃ₜ S) a) := fun a =>
      (h _ _).2 (hs (p a))
    refine ⟨Equiv.ofBijective (fun x => p ((f : S ≃ₜ S) (s x))) ⟨fun x y hxy => ?_, fun y => ?_⟩, h0⟩
    · rw [← hs x, ← hs y, (h (s x) (s y)).1 hxy]
    · obtain ⟨a, ha⟩ := (f : S ≃ₜ S).surjective (s y)
      exact ⟨p a, (h0 a).trans (by rw [ha, hs])⟩
  · obtain ⟨e, he⟩ := h
    rw [← he, ← he, e.injective.eq_iff]

/-- A class is symmetric as soon as one of its representatives is. -/
theorem mem_symmetricMod_of_isotopic {f g : homeoGroup o P}
    (h : (QuotientGroup.mk f : HomeoMod o P) = QuotientGroup.mk g)
    (hg : ∀ x y, p ((g : S ≃ₜ S) x) = p ((g : S ≃ₜ S) y) ↔ p x = p y) :
    (QuotientGroup.mk f : HomeoMod o P) ∈ symmetricMod o P p :=
  h ▸ Subgroup.mem_map.2 ⟨g, hg, rfl⟩

/-- One sheet: every class is symmetric. -/
theorem symmetricMod_of_injective (hp : Function.Injective p) : symmetricMod o P p = ⊤ :=
  top_unique fun c _ => c.inductionOn fun f => Subgroup.mem_map.2
    ⟨f, fun _ _ => hp.eq_iff.trans ((f : S ≃ₜ S).injective.eq_iff.trans hp.eq_iff.symm), rfl⟩

/-- One fibre: every class is symmetric. -/
theorem symmetricMod_const (x : X) : symmetricMod o P (fun _ => x) = ⊤ :=
  top_unique fun c _ => c.inductionOn fun f => Subgroup.mem_map.2 ⟨f, fun _ _ => Iff.rfl, rfl⟩

/-- The class of a generator of the deck group is symmetric. -/
theorem mk_mem_symmetricMod [TopologicalSpace X] {τ : homeoGroup o P}
    (hp : Homeomorph.IsOrbitMap (τ : S ≃ₜ S) p) :
    (QuotientGroup.mk τ : HomeoMod o P) ∈ symmetricMod o P p :=
  Subgroup.mem_map.2 ⟨τ, mem_fibrePreserving_of_semiconjBy hp (Commute.refl _) rfl, rfl⟩

/-- For a double cover, the symmetric classes are those with a representative commuting with the
deck transformation. -/
theorem mem_symmetricMod_iff_commute {τ : homeoGroup o P}
    (hp : ∀ x y, p x = p y ↔ y = x ∨ y = (τ : S ≃ₜ S) x) (c : HomeoMod o P) :
    c ∈ symmetricMod o P p ↔ ∃ f : homeoGroup o P, Commute f τ ∧ QuotientGroup.mk f = c := by
  rw [symmetricMod_eq_map_centralizer hp, Subgroup.mem_map]
  exact exists_congr fun f => and_congr Subgroup.mem_centralizer_singleton_iff Iff.rfl

/-- For a double cover, symmetric classes commute with the class of the deck transformation. -/
theorem commute_of_mem {τ : homeoGroup o P}
    (hp : ∀ x y, p x = p y ↔ y = x ∨ y = (τ : S ≃ₜ S) x) {c : HomeoMod o P}
    (hc : c ∈ symmetricMod o P p) : Commute c (QuotientGroup.mk τ) := by
  obtain ⟨f, hf, rfl⟩ := (mem_symmetricMod_iff_commute hp c).1 hc
  exact hf.map (QuotientGroup.mk' _)

end Symmetric

section SixPoints

open HomeoExamples

/-- Example and non-example on the sphere with six marked points: for the double cover branched
at the poles of the third axis the class of the half turn is non-trivial and symmetric and the
quarter turn about the second axis is not symmetric. -/
theorem exists_symmetricMod_ne_top :
    ∃ τ c : homeoGroup (Manifold.sphereOrientation 2) axisPoints,
      τ * τ = 1 ∧ (QuotientGroup.mk τ : HomeoMod (Manifold.sphereOrientation 2) axisPoints) ≠ 1 ∧
        (QuotientGroup.mk τ : HomeoMod (Manifold.sphereOrientation 2) axisPoints) ∈
          symmetricMod _ _ (Quotient.mk
            (MulAction.orbitRel (Subgroup.zpowers (τ : UnitSphere ≃ₜ UnitSphere)) UnitSphere)) ∧
        (QuotientGroup.mk c : HomeoMod (Manifold.sphereOrientation 2) axisPoints) ∉
          symmetricMod _ _ (Quotient.mk
            (MulAction.orbitRel (Subgroup.zpowers (τ : UnitSphere ≃ₜ UnitSphere)) UnitSphere)) := by
  obtain ⟨τ, hτ⟩ := exists_rotation halfTurnZ det_halfTurnZ_pos fun v => by
    simp [halfTurnZ, Fin.exists_fin_succ, neg_eq_iff_eq_neg, or_comm]
  obtain ⟨c, hc⟩ := exists_rotation quarterTurnY det_quarterTurnY_pos fun v => by
    simp [quarterTurnY, Fin.exists_fin_succ, neg_eq_iff_eq_neg]
    tauto
  let e : Fin 3 → UnitSphere := fun i => ⟨EuclideanSpace.single i 1, by simp⟩
  have he : ∀ i, e i ∈ axisPoints := fun i => ⟨i, Or.inl (by simp [e])⟩
  have hinv : τ * τ = 1 := by
    refine Subtype.ext (Homeomorph.ext fun x => Subtype.ext ?_)
    change (((τ : UnitSphere ≃ₜ UnitSphere) ((τ : UnitSphere ≃ₜ UnitSphere) x) : UnitSphere) : Space) = x
    rw [hτ, hτ]
    ext i
    fin_cases i <;> simp [halfTurnZ]
  have horb := Homeomorph.isOrbitMap_quotientMk (τ : UnitSphere ≃ₜ UnitSphere)
  refine ⟨τ, c, hinv, fun h => ?_, mk_mem_symmetricMod horb, fun h => ?_⟩
  · have h1 := congrArg (fun x : UnitSphere => (x : Space) 0)
      (apply_eq_of_mk_eq axisPoints_finite (f := τ) (g := 1) h (he 0))
    simp only [hτ] at h1
    norm_num [halfTurnZ, e] at h1
  · obtain ⟨f, hcomm, hfc⟩ := (mem_symmetricMod_iff_commute
      (horb.apply_eq_iff_of_involutive fun x =>
        congrArg (fun k : homeoGroup (Manifold.sphereOrientation 2) axisPoints =>
          (k : UnitSphere ≃ₜ UnitSphere) x) hinv) _).1 h
    have hval : (f : UnitSphere ≃ₜ UnitSphere) (e 2) = (c : UnitSphere ≃ₜ UnitSphere) (e 2) :=
      apply_eq_of_mk_eq axisPoints_finite hfc (he 2)
    have hfix : (τ : UnitSphere ≃ₜ UnitSphere) (e 2) = e 2 := by
      refine Subtype.ext ?_
      rw [hτ]
      ext i
      fin_cases i <;> simp [halfTurnZ, e]
    have h1 : (τ : UnitSphere ≃ₜ UnitSphere) ((c : UnitSphere ≃ₜ UnitSphere) (e 2)) = (c : UnitSphere ≃ₜ UnitSphere) (e 2) := by
      rw [← hval]
      have h2 := congrArg
        (fun k : homeoGroup (Manifold.sphereOrientation 2) axisPoints => (k : UnitSphere ≃ₜ UnitSphere) (e 2))
        hcomm
      change (f : UnitSphere ≃ₜ UnitSphere) ((τ : UnitSphere ≃ₜ UnitSphere) (e 2)) =
        (τ : UnitSphere ≃ₜ UnitSphere) ((f : UnitSphere ≃ₜ UnitSphere) (e 2)) at h2
      rw [hfix] at h2
      exact h2.symm
    have h3 := congrArg (fun x : UnitSphere => (x : Space) 0) h1
    simp only [hτ, hc] at h3
    norm_num [halfTurnZ, quarterTurnY, e] at h3

/-- For a deck group of order four fibre-preserving is not commuting: the half turn about the
third axis is symmetric for the quarter turn about the second, and their classes do not commute. -/
theorem exists_mem_not_commute :
    ∃ τ c : homeoGroup (Manifold.sphereOrientation 2) axisPoints,
      (QuotientGroup.mk c : HomeoMod (Manifold.sphereOrientation 2) axisPoints) ∈ symmetricMod _ _ (Quotient.mk
            (MulAction.orbitRel (Subgroup.zpowers (τ : UnitSphere ≃ₜ UnitSphere)) UnitSphere)) ∧
        ¬ Commute (QuotientGroup.mk c : HomeoMod (Manifold.sphereOrientation 2) axisPoints)
            (QuotientGroup.mk τ) := by
  obtain ⟨τ, hτ⟩ := exists_rotation quarterTurnY det_quarterTurnY_pos fun v => by
    simp [quarterTurnY, Fin.exists_fin_succ, neg_eq_iff_eq_neg]
    tauto
  obtain ⟨c, hc⟩ := exists_rotation halfTurnZ det_halfTurnZ_pos fun v => by
    simp [halfTurnZ, Fin.exists_fin_succ, neg_eq_iff_eq_neg, or_comm]
  refine ⟨τ, c, Subgroup.mem_map.2 ⟨c, mem_fibrePreserving_of_semiconjBy
    (σ := (τ : UnitSphere ≃ₜ UnitSphere)⁻¹) (Homeomorph.isOrbitMap_quotientMk _) ?_
    (Subgroup.zpowers_inv), rfl⟩, fun h => ?_⟩
  · rw [SemiconjBy, eq_inv_mul_iff_mul_eq]
    refine Homeomorph.ext fun x => Subtype.ext ?_
    change (((τ : UnitSphere ≃ₜ UnitSphere) ((c : UnitSphere ≃ₜ UnitSphere)
      ((τ : UnitSphere ≃ₜ UnitSphere) x)) : UnitSphere) : Space) = (c : UnitSphere ≃ₜ UnitSphere) x
    rw [hτ, hc, hτ, hc]
    ext i
    fin_cases i <;> simp [halfTurnZ, quarterTurnY]
  · let z : UnitSphere := ⟨EuclideanSpace.single 2 1, by simp⟩
    have hz : z ∈ axisPoints := ⟨2, Or.inl (by simp [z])⟩
    have h1 := congrArg (fun x : UnitSphere => (x : Space) 0)
      (apply_eq_of_mk_eq axisPoints_finite (f := c * τ) (g := τ * c)
        (by exact h.eq) hz)
    change (((c : UnitSphere ≃ₜ UnitSphere) ((τ : UnitSphere ≃ₜ UnitSphere) z) : UnitSphere) : Space) 0 =
      (((τ : UnitSphere ≃ₜ UnitSphere) ((c : UnitSphere ≃ₜ UnitSphere) z) : UnitSphere) : Space) 0 at h1
    simp only [hτ, hc] at h1
    norm_num [halfTurnZ, quarterTurnY, z] at h1
    change (-1 : ℝ) = 1 at h1
    norm_num at h1

/-- The deck transformation need not keep the marked points: the half turn about the axis through
`(3/5, 4/5, 0)` does not, and the half turn about the third axis is a non-trivial symmetric class
for its double cover. -/
theorem exists_deck_notMem :
    ∃ σ : UnitSphere ≃ₜ UnitSphere, σ ∉ homeoGroup (Manifold.sphereOrientation 2) axisPoints ∧
      ∃ c ∈ symmetricMod (Manifold.sphereOrientation 2) axisPoints (Quotient.mk
            (MulAction.orbitRel (Subgroup.zpowers (σ : UnitSphere ≃ₜ UnitSphere)) UnitSphere)), c ≠ 1 := by
  let A : Space ≃ₗᵢ[ℝ] Space :=
    { toFun := fun v => !₂[-7 / 25 * v 0 + 24 / 25 * v 1, 24 / 25 * v 0 + 7 / 25 * v 1, -v 2]
      invFun := fun v => !₂[-7 / 25 * v 0 + 24 / 25 * v 1, 24 / 25 * v 0 + 7 / 25 * v 1, -v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun v => by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun v => by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]; ring_nf }
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  let σ : UnitSphere ≃ₜ UnitSphere :=
    { toEquiv := Manifold.sphereEquiv A
      continuous_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) A).continuous
      continuous_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) A.symm).continuous }
  have hσ : ∀ x, (σ x : Space) = A x := fun _ => rfl
  obtain ⟨c, hc⟩ := exists_rotation halfTurnZ det_halfTurnZ_pos fun v => by
    simp [halfTurnZ, Fin.exists_fin_succ, neg_eq_iff_eq_neg, or_comm]
  let e : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have he : e ∈ axisPoints := ⟨0, Or.inl (by simp [e])⟩
  refine ⟨σ, fun h => ?_, QuotientGroup.mk c, Subgroup.mem_map.2 ⟨c,
    mem_fibrePreserving_of_semiconjBy (Homeomorph.isOrbitMap_quotientMk σ) ?_ rfl, rfl⟩,
    fun h => ?_⟩
  · obtain ⟨i, hi⟩ := h.2.2.le ⟨e, he, rfl⟩
    rw [hσ] at hi
    fin_cases i <;> norm_num [A, e, Fin.ext_iff] at hi
  · refine Homeomorph.ext fun x => Subtype.ext ?_
    change (((c : UnitSphere ≃ₜ UnitSphere) (σ x) : UnitSphere) : Space) =
      (σ ((c : UnitSphere ≃ₜ UnitSphere) x) : UnitSphere)
    rw [hc, hσ, hσ, hc]
    ext i
    fin_cases i <;> simp [A, halfTurnZ] <;> ring
  · have h1 := congrArg (fun x : UnitSphere => (x : Space) 0)
      (apply_eq_of_mk_eq axisPoints_finite (f := c) (g := 1) h he)
    simp only [hc] at h1
    norm_num [halfTurnZ, e] at h1

end SixPoints

end SymmetricSanity

end Surface
