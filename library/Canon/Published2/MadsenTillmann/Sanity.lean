import Canon.CobordismProgram.MadsenTillmann.Sanity
import Canon.Published2.MadsenTillmann

/-!
# Tests for the maps of Madsen–Tillmann spectra over a map of base spaces

The disc bundle of `θ ∘ f` is the pullback of that of `θ`.  The map of Thom spaces sends only the base
point to the base point, and it is a closed embedding if `f` is one.  The maps of spectra are
functorial.
-/

namespace Published2.MadsenTillmann

open CategoryTheory CobordismProgram CobordismProgram.MadsenTillmann MadsenTillmannSanity Topology

variable {d : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (f : C(Y, X)) (g : C(Z, Y)) (n : ℕ)

/-- The disc bundle of `θ ∘ f` is the pullback of the disc bundle of `θ`. -/
theorem isEmbedding_discMap :
    IsEmbedding (fun p : Disc (θ.comp f) n => (p.1.1, discMap θ f n p)) ∧
      Set.range (fun p : Disc (θ.comp f) n => (p.1.1, discMap θ f n p)) =
        {q | f q.1 = q.2.1.1} := by
  refine ⟨⟨.of_comp (by fun_prop) (g := fun q : Y × Disc θ n => (q.1, q.2.1.2)) (by fun_prop)
    IsInducing.subtypeVal, fun p q h => ?_⟩, ?_⟩
  · exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h).1 (congrArg (fun r => r.2.1.2) h))
  · refine Set.ext fun q => ⟨?_, fun h => ?_⟩
    · rintro ⟨p, rfl⟩
      rfl
    · obtain ⟨y, ⟨⟨x, v⟩, hx⟩⟩ := q
      obtain rfl : f y = x := h
      exact ⟨⟨(y, v), hx⟩, rfl⟩

/-- The identity of the base space induces the identity of the disc bundle. -/
theorem discMap_id : discMap θ (ContinuousMap.id X) n = ContinuousMap.id (Disc θ n) :=
  rfl

/-- The map of Thom spaces on a point of the disc bundle. -/
theorem thomMap_mk (p : Disc (θ.comp f) n) :
    thomMap θ f n (ThomSpace.mk _ p) = ThomSpace.mk θ (discMap θ f n p) :=
  rfl

/-- The map of Thom spaces sends only the base point to the base point. -/
theorem thomMap_eq_base_iff (z : ThomSpace (θ.comp f) n) :
    thomMap θ f n z = ThomSpace.base θ n ↔ z = ThomSpace.base _ n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  induction z using Quot.ind with
  | _ a =>
  rcases a with p | _
  · exact ThomSpace.mk_eq_base _
      (le_antisymm p.2.2.2 (not_lt.1 fun hp => mk_ne_base θ (p := discMap θ f n p) hp h))
  · rfl

/-- A point of the Thom space is the base point or the class of a vector of length less than one. -/
theorem eq_base_or_exists_mk (z : ThomSpace θ n) :
    z = ThomSpace.base θ n ∨ ∃ p : Disc θ n, ‖p.1.2‖ < 1 ∧ z = ThomSpace.mk θ p := by
  induction z using Quot.ind with
  | _ a =>
  rcases a with p | _
  · exact (eq_or_lt_of_le p.2.2.2).imp (ThomSpace.mk_eq_base θ) fun h => ⟨p, h, rfl⟩
  · exact Or.inl rfl

/-- The map of disc bundles over a closed embedding is a closed embedding. -/
theorem isClosedEmbedding_discMap (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (discMap θ f n) := by
  refine ⟨⟨.of_comp (discMap θ f n).continuous continuous_subtype_val
    ((hf.isInducing.prodMap IsInducing.id).comp IsInducing.subtypeVal), fun p q h => ?_⟩, ?_⟩
  · exact Subtype.ext (Prod.ext (hf.injective (congrArg (fun r => r.1.1) h))
      (congrArg (fun r => r.1.2) h))
  · convert hf.isClosed_range.preimage (continuous_fst.comp continuous_subtype_val :
      Continuous fun q : Disc θ n => q.1.1)
    refine Set.ext fun q => ⟨fun ⟨p, hp⟩ => ⟨p.1.1, congrArg (fun r => r.1.1) hp⟩, fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨⟨x, v⟩, hx⟩ := q
    obtain rfl : f y = x := hy
    exact ⟨⟨(y, v), hx⟩, rfl⟩

/-- The map of Thom spaces over a closed embedding is a closed embedding. -/
theorem isClosedEmbedding_thomMap (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (thomMap θ f n) := by
  have hd := isClosedEmbedding_discMap θ f n hf
  refine .of_continuous_injective_isClosedMap (thomMap θ f n).continuous (fun z w h => ?_)
    fun C hC => ?_
  · rcases eq_base_or_exists_mk _ n z with rfl | ⟨p, hp, rfl⟩
    · exact ((thomMap_eq_base_iff θ f n w).1 h.symm).symm
    · rcases eq_base_or_exists_mk _ n w with rfl | ⟨q, hq, rfl⟩
      · exact (thomMap_eq_base_iff θ f n _).1 h
      · exact congrArg _ (hd.injective (eq_of_mk_eq θ (p := discMap θ f n p) hp h))
  · refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, isClosed_discrete _⟩)
    have hset : Sum.inl ⁻¹' (Quot.mk (Rel θ n) ⁻¹' (thomMap θ f n '' C)) =
        discMap θ f n '' {p | ThomSpace.mk _ p ∈ C} ∪
          {q | ‖q.1.2‖ = 1 ∧ ThomSpace.base _ n ∈ C} := by
      refine Set.ext fun q => ⟨?_, ?_⟩
      · rintro ⟨z, hz, hq⟩
        rcases eq_base_or_exists_mk _ n z with rfl | ⟨p, hp, rfl⟩
        · exact Or.inr ⟨le_antisymm q.2.2.2 (not_lt.1 fun h => mk_ne_base θ h hq.symm), hz⟩
        · exact Or.inl ⟨p, hz, eq_of_mk_eq θ (p := discMap θ f n p) hp hq⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨hq, h⟩)
        · exact ⟨_, hp, rfl⟩
        · exact ⟨_, h, (ThomSpace.mk_eq_base θ hq).symm⟩
    refine Eq.subst (motive := fun W => IsClosed W) hset.symm
      ((hd.isClosedMap _ (hC.preimage (continuous_quot_mk.comp continuous_inl))).union ?_)
    exact (isClosed_eq (by fun_prop) continuous_const).inter isClosed_const

/-- The identity induces the identity. -/
theorem map_id : map θ (ContinuousMap.id X) = 𝟙 (madsenTillmann θ) :=
  SequentialSpectrum.hom_ext fun n => Quot.ind fun a => by cases a <;> rfl

/-- The maps of spectra compose. -/
theorem map_comp : map θ (f.comp g) = map (θ.comp f) g ≫ map θ f :=
  SequentialSpectrum.hom_ext fun n => Quot.ind fun a => by cases a <;> rfl

end Published2.MadsenTillmann
