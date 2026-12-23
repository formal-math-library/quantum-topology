/-
Maps, homeomorphisms and isotopies of the double of a surface.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Surface.ExtendedMappingClassGroup
import Canon.TopManifold.Double

/-!
# Folding and doubling

Two copies of a space glued along its boundary fold back onto it; a homeomorphism of the space
acts on both copies at once, and so does an isotopy of such homeomorphisms.

* `NormalSurfaces.Conjugacy.exists_map_of_double`: maps of the copies which agree on the boundary
  make one map of the double.
* `NormalSurfaces.Conjugacy.exists_fold`: the retraction onto the copy.
* `NormalSurfaces.Conjugacy.exists_homeomorph_double`: the doubled homeomorphism.
* `NormalSurfaces.Conjugacy.mk_double_eq_mk`: isotopic homeomorphisms have isotopic doubles.
* `NormalSurfaces.Conjugacy.mk_conj_double`: doubles of conjugate classes are conjugate.
-/

open Set Topology TopManifold Homeomorph
open scoped unitInterval

namespace NormalSurfaces.Conjugacy

variable {F D Y : Type*} [TopologicalSpace F] [TopologicalSpace D] [TopologicalSpace Y]
  {j₁ j₂ : F → D}

/-- Maps of the two closed copies that agree where the copies meet make one map. -/
private theorem exists_map_of_cover {A : Type*} [TopologicalSpace A] {k₁ k₂ : A → D}
    (h₁ : IsClosedEmbedding k₁) (h₂ : IsClosedEmbedding k₂) (hc : range k₁ ∪ range k₂ = univ)
    (a b : C(A, Y)) (hab : ∀ x y, k₁ x = k₂ y → a x = b y) :
    ∃ q : C(D, Y), (∀ x, q (k₁ x) = a x) ∧ ∀ x, q (k₂ x) = b x := by
  classical
  have hcov : ∀ p, p ∈ range k₁ ∪ range k₂ := fun p => hc ▸ mem_univ p
  let q : D → Y := fun p =>
    if h : p ∈ range k₁ then a h.choose else b ((hcov p).resolve_left h).choose
  have hq₁ : ∀ x, q (k₁ x) = a x := fun x => by
    simp only [q, mem_range_self, dite_true]
    exact congrArg a (h₁.injective (mem_range_self x : k₁ x ∈ range k₁).choose_spec)
  have hq₂ : ∀ x, q (k₂ x) = b x := fun x => by
    simp only [q]
    split_ifs with h
    · exact hab _ _ h.choose_spec
    · exact congrArg b (h₂.injective ((hcov (k₂ x)).resolve_left h).choose_spec)
  have hcont : ∀ (k : A → D) (c : C(A, Y)), IsClosedEmbedding k → (∀ x, q (k x) = c x) →
      ContinuousOn q (range k) := fun k c hk hqk => by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (range k).domRestrict q = c ∘ hk.isEmbedding.toHomeomorph.symm := by
      funext p
      obtain ⟨x, rfl⟩ := hk.isEmbedding.toHomeomorph.surjective p
      rw [Function.comp_apply, Homeomorph.symm_apply_apply]
      exact hqk x
    rw [this]
    exact c.continuous.comp (Homeomorph.continuous _)
  refine ⟨⟨q, ?_⟩, hq₁, hq₂⟩
  rw [← continuousOn_univ, ← hc]
  exact (hcont k₁ a h₁ hq₁).union_of_isClosed (hcont k₂ b h₂ hq₂) h₁.isClosed_range
    h₂.isClosed_range

variable (hj : IsGluedDouble 2 j₁ j₂)
include hj

/-- A point of the double is on one of the copies. -/
theorem eq_or_eq_of_double (p : D) : (∃ x, j₁ x = p) ∨ ∃ x, j₂ x = p :=
  (hj.2.2.1 ▸ mem_univ p : p ∈ range j₁ ∪ range j₂)

/-- The copies agree on the boundary. -/
theorem eq_of_mem_boundary {x : F} (hx : x ∈ boundary 2 F) : j₁ x = j₂ x :=
  (hj.2.2.2 x x).2 ⟨rfl, hx⟩

/-- The copies change their roles. -/
theorem double_symm : IsGluedDouble 2 j₂ j₁ := by
  refine ⟨hj.2.1, hj.1, by rw [union_comm]; exact hj.2.2.1, fun x y => ?_⟩
  rw [eq_comm, hj.2.2.2]
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

/-- Maps of the copies that agree on the boundary make one map of the double. -/
theorem exists_map_of_double (a b : C(F, Y)) (hab : ∀ x ∈ boundary 2 F, a x = b x) :
    ∃ q : C(D, Y), (∀ x, q (j₁ x) = a x) ∧ ∀ x, q (j₂ x) = b x :=
  exists_map_of_cover hj.1 hj.2.1 hj.2.2.1 a b fun x y h => by
    obtain ⟨rfl, hx⟩ := (hj.2.2.2 x y).1 h
    exact hab x hx

/-- The double folds onto one copy. -/
theorem exists_fold : ∃ q : C(D, F), (∀ x, q (j₁ x) = x) ∧ ∀ x, q (j₂ x) = x :=
  exists_map_of_double hj (ContinuousMap.id F) (ContinuousMap.id F) fun _ _ => rfl

/-- The swap of the copies. -/
theorem exists_swap : ∃ S : D ≃ₜ D, (∀ x, S (j₁ x) = j₂ x) ∧ ∀ x, S (j₂ x) = j₁ x := by
  obtain ⟨s, h₁, h₂⟩ := exists_map_of_double hj ⟨j₂, hj.2.1.continuous⟩ ⟨j₁, hj.1.continuous⟩
    fun x hx => (eq_of_mem_boundary hj hx).symm
  have hinv : ∀ p, s (s p) = p := fun p => by
    rcases eq_or_eq_of_double hj p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [h₁]; exact h₂ x
    · rw [h₂]; exact h₁ x
  exact ⟨⟨⟨s, s, hinv, hinv⟩, s.continuous, s.continuous⟩, h₁, h₂⟩

/-- A homeomorphism acts on both copies at once. -/
theorem exists_homeomorph_double (f : F ≃ₜ F) :
    ∃ Df : D ≃ₜ D, (∀ x, Df (j₁ x) = j₁ (f x)) ∧ ∀ x, Df (j₂ x) = j₂ (f x) := by
  have hbd : ∀ e : F ≃ₜ F, ∀ x ∈ boundary 2 F, j₁ (e x) = j₂ (e x) := fun e x hx =>
    eq_of_mem_boundary hj ((TopManifold.image_boundary (n := 2) e).subset (mem_image_of_mem _ hx))
  obtain ⟨a, ha₁, ha₂⟩ := exists_map_of_double hj ⟨j₁ ∘ f, hj.1.continuous.comp f.continuous⟩
    ⟨j₂ ∘ f, hj.2.1.continuous.comp f.continuous⟩ (hbd f)
  obtain ⟨b, hb₁, hb₂⟩ := exists_map_of_double hj
    ⟨j₁ ∘ f.symm, hj.1.continuous.comp f.symm.continuous⟩
    ⟨j₂ ∘ f.symm, hj.2.1.continuous.comp f.symm.continuous⟩ (hbd f.symm)
  refine ⟨⟨⟨a, b, fun p => ?_, fun p => ?_⟩, a.continuous, b.continuous⟩, ha₁, ha₂⟩ <;>
    rcases eq_or_eq_of_double hj p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    simp [ha₁, ha₂, hb₁, hb₂]

/-- A homeomorphism of the double is known from the two copies. -/
theorem eq_of_eqOn_copies {u v : D ≃ₜ D} (h₁ : ∀ x, u (j₁ x) = v (j₁ x))
    (h₂ : ∀ x, u (j₂ x) = v (j₂ x)) : u = v :=
  Homeomorph.ext fun p => by
    rcases eq_or_eq_of_double hj p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [h₁ x, h₂ x]

/-- Isotopic homeomorphisms have isotopic doubles. -/
theorem mk_double_eq_mk {f g : F ≃ₜ F} {Df Dg : D ≃ₜ D}
    (hf : (∀ x, Df (j₁ x) = j₁ (f x)) ∧ ∀ x, Df (j₂ x) = j₂ (f x))
    (hg : (∀ x, Dg (j₁ x) = j₁ (g x)) ∧ ∀ x, Dg (j₂ x) = j₂ (g x))
    (h : MappingClassGroup.mk f = MappingClassGroup.mk g) :
    MappingClassGroup.mk Df = MappingClassGroup.mk Dg := by
  obtain ⟨K, hK0, hK1, hK⟩ := isotopicThrough_iff.1
    (mk_eq_mk_iff_isotopicThrough.1 (h : (QuotientGroup.mk _ : MappingClassGroup F) = _))
  obtain ⟨Q, hQ₁, hQ₂⟩ := exists_map_of_cover (A := I × F) (D := I × D) (Y := D)
    (k₁ := Prod.map id j₁) (k₂ := Prod.map id j₂) (IsClosedEmbedding.id.prodMap hj.1)
    (IsClosedEmbedding.id.prodMap hj.2.1)
    (by rw [range_prodMap, range_prodMap, ← prod_union, hj.2.2.1, range_id, univ_prod_univ])
    ⟨fun p => j₁ (K p), hj.1.continuous.comp K.continuous⟩
    ⟨fun p => j₂ (K p), hj.2.1.continuous.comp K.continuous⟩ fun p q hpq => by
      obtain ⟨hpq₂, hx⟩ := (hj.2.2.2 p.2 q.2).1 (congrArg Prod.snd hpq)
      obtain ⟨k, -, hk⟩ := hK p.1
      obtain rfl : p = q := Prod.ext (congrArg Prod.fst hpq :) hpq₂
      show j₁ (K p) = j₂ (K p)
      rw [← Prod.mk.eta (p := p), ← hk]
      exact eq_of_mem_boundary hj ((TopManifold.image_boundary (n := 2) k).subset
        (mem_image_of_mem _ hx))
  refine mk_eq_mk_iff_isotopicThrough.2 (isotopicThrough_iff.2 ⟨Q, fun p => ?_, fun p => ?_,
    fun t => ?_⟩)
  · rcases eq_or_eq_of_double hj p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (hQ₁ (0, x)).trans ((congrArg j₁ (hK0 x)).trans (hf.1 x).symm)
    · exact (hQ₂ (0, x)).trans ((congrArg j₂ (hK0 x)).trans (hf.2 x).symm)
  · rcases eq_or_eq_of_double hj p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (hQ₁ (1, x)).trans ((congrArg j₁ (hK1 x)).trans (hg.1 x).symm)
    · exact (hQ₂ (1, x)).trans ((congrArg j₂ (hK1 x)).trans (hg.2 x).symm)
  · obtain ⟨k, -, hk⟩ := hK t
    obtain ⟨Dk, hk₁, hk₂⟩ := exists_homeomorph_double hj k
    refine ⟨Dk, Subgroup.mem_top _, fun p => ?_⟩
    rcases eq_or_eq_of_double hj p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (hk₁ x).trans ((congrArg j₁ (hk x)).trans (hQ₁ (t, x)).symm)
    · exact (hk₂ x).trans ((congrArg j₂ (hk x)).trans (hQ₂ (t, x)).symm)

/-- The double of a conjugator conjugates the doubles. -/
theorem mk_conj_double {f g h : F ≃ₜ F} {Df Dg Dh : D ≃ₜ D}
    (hf : (∀ x, Df (j₁ x) = j₁ (f x)) ∧ ∀ x, Df (j₂ x) = j₂ (f x))
    (hg : (∀ x, Dg (j₁ x) = j₁ (g x)) ∧ ∀ x, Dg (j₂ x) = j₂ (g x))
    (hh : (∀ x, Dh (j₁ x) = j₁ (h x)) ∧ ∀ x, Dh (j₂ x) = j₂ (h x))
    (e : MappingClassGroup.mk h * MappingClassGroup.mk f * (MappingClassGroup.mk h)⁻¹ =
      MappingClassGroup.mk g) :
    MappingClassGroup.mk Dh * MappingClassGroup.mk Df * (MappingClassGroup.mk Dh)⁻¹ =
      MappingClassGroup.mk Dg := by
  obtain ⟨Di, hi⟩ := exists_homeomorph_double hj (h * f * h⁻¹)
  have hinv : ∀ x, Dh⁻¹ (j₁ x) = j₁ (h⁻¹ x) ∧ Dh⁻¹ (j₂ x) = j₂ (h⁻¹ x) := fun x => by
    constructor <;> refine Dh.injective ?_ <;> simp [hh.1, hh.2]
  have hDi : Di = Dh * Df * Dh⁻¹ := eq_of_eqOn_copies hj
    (fun x => by simp [hi.1, hh.1, hf.1, (hinv x).1])
    fun x => by simp [hi.2, hh.2, hf.2, (hinv x).2]
  have := mk_double_eq_mk hj hi hg e
  rw [hDi] at this
  exact this

end NormalSurfaces.Conjugacy
