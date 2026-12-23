/-
Tests of the components of a bordism and of their genera.
-/
import Canon.Published2.Bordism.Components
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Surface.TypeGenus
import Canon.Surface.Basic.Witnesses.AllTypes

/-!
# Tests of the components of a bordism

The components of a mapping cylinder are those of its two ends, and the three circles of a pair of
pants lie in one component.  The genera are the numbers that the Euler characteristic gives; discs,
cylinders and pairs of pants have genus zero, and every genus occurs.
-/

namespace Published2.Bordism.ComponentsSanity

open scoped Manifold ContDiff
open Set Function BordismB AlgebraicTopology

section Ends

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **Value.** The component of the point `x` of `M` goes to the component of the corresponding
point of the incoming boundary. -/
theorem inComponent_mk (W : BordismB M N) (x : M.carrier) :
    inComponent W (ConnectedComponents.mk x) =
      ConnectedComponents.mk (W.inCollar (Manifold.halfLineMk 0, x)) :=
  rfl

/-- **Value.** The component of the point `y` of `N` goes to the component of the corresponding
point of the outgoing boundary. -/
theorem outComponent_mk (W : BordismB M N) (y : N.carrier) :
    outComponent W (ConnectedComponents.mk y) =
      ConnectedComponents.mk (W.outCollar (Manifold.halfLineMk 0, y)) :=
  rfl

/-- The two maps are the cospan of components in the lemmas of the library. -/
theorem inComponent_eq_compIn (W : BordismB M N) :
    inComponent W = W.compIn ∧ outComponent W = W.compOut :=
  ⟨rfl, rfl⟩

/-- **Example.** The components of the mapping cylinder of a diffeomorphism `f` correspond to the
components of its incoming boundary. -/
theorem bijective_inComponent_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    Bijective (inComponent (ofDiffeo f hf)) :=
  bijective_compIn_ofDiffeo f hf

/-- **Example.** In the mapping cylinder of a diffeomorphism `f` the outgoing component of `f x` and
the incoming component of `x` lie in the same component. -/
theorem outComponent_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : M.carrier) :
    outComponent (ofDiffeo f hf) (ConnectedComponents.mk (f x)) =
      inComponent (ofDiffeo f hf) (ConnectedComponents.mk x) :=
  compOut_ofDiffeo f hf x

/-- **Property.** Reversing a bordism exchanges its two ends. -/
theorem inComponent_reverse (W : BordismB M N) :
    inComponent W.reverse = outComponent W ∧ outComponent W.reverse = inComponent W :=
  ⟨rfl, rfl⟩

end Ends

/-- **Example.** The two incoming circles of a pair of pants lie in one component, which also holds
the outgoing circle. -/
theorem inComponent_pants (c : ConnectedComponents (circle.sum circle).carrier)
    (d : ConnectedComponents circle.carrier) : inComponent pants c = outComponent pants d := by
  have := connectedSpace_pants
  exact Subsingleton.elim _ _

section Genus

variable {M N : ClosedOrientedManifold 1}

/-- **Property.** The components of every two-dimensional bordism have genera, so the notion is
never void. -/
theorem isComponentGenus_genus (W : BordismB M N) : IsComponentGenus W (genus W) :=
  fun c => ⟨_, isTyped W c⟩

/-- **Property.** The genera are determined by the bordism. -/
theorem isComponentGenus_iff (W : BordismB M N) (g : ConnectedComponents W.carrier → ℕ) :
    IsComponentGenus W g ↔ g = genus W := by
  refine ⟨fun h => funext fun c => ?_, fun h => h ▸ isComponentGenus_genus W⟩
  obtain ⟨n, hn⟩ := h c
  exact hn.genus_unique (isTyped W c)

/-- **Property.** The formula of the source: the genus `g` of a component `c` is given by its Euler
characteristic and the number `k` of boundary circles in it, `χ + k = 2 - 2 g`. -/
theorem isComponentGenus_iff_eulerCharacteristic (W : BordismB M N)
    (g : ConnectedComponents W.carrier → ℕ) :
    IsComponentGenus W g ↔ ∀ c : ConnectedComponents W.carrier,
      eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) +
        Nat.card {e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier //
          Sum.elim (inComponent W) (outComponent W) e = c} = 2 - 2 * g c := by
  have hcount : ∀ c, Nat.card {e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier //
      Sum.elim (inComponent W) (outComponent W) e = c} = endCount W c := by
    intro c
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    rintro (i | j)
    · rw [mk_endCircles_inl]
      rfl
    · rw [mk_endCircles_inr]
      rfl
  have hχ : ∀ c, eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) =
      2 - 2 * genus W c - endCount W c := fun c =>
    (isTyped W c).eulerCharacteristic_eq_of_compact.2
  rw [isComponentGenus_iff, funext_iff]
  refine forall_congr' fun c => ?_
  rw [hcount, hχ]
  omega

/-- **Value.** The disc and the pair of pants have genus zero. -/
theorem isComponentGenus_disc_pants :
    IsComponentGenus disc (fun _ => 0) ∧ IsComponentGenus pants fun _ => 0 :=
  ⟨(isComponentGenus_iff _ _).2 (funext fun c => (genus_disc c).symm),
    (isComponentGenus_iff _ _).2 (funext fun c => (genus_pants c).symm)⟩

/-- **Value.** The components of a mapping cylinder are annuli, of genus zero. -/
theorem isComponentGenus_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    IsComponentGenus (ofDiffeo f hf) fun _ => 0 :=
  (isComponentGenus_iff _ _).2 (funext fun c => (genus_ofDiffeo f hf c).symm)

/-- **Example.** For all `g` and `n` there is a connected surface of genus `g` with `n` outgoing
boundary circles. -/
theorem exists_isComponentGenus (g n : ℕ) :
    ∃ W : BordismB (ClosedOrientedManifold.empty 1) (BraidRep.tensorPow circle n),
      ConnectedSpace W.carrier ∧ IsComponentGenus W fun _ => g := by
  obtain ⟨A, hA⟩ := Surface.exists_isOfType g n 0
  obtain ⟨W, hW, hg, -⟩ := hA.exists_bordism_tensorPow
  exact ⟨W, hW, (isComponentGenus_iff _ _).2 (funext fun c => (hg c).symm)⟩

/-- **Non-example.** A disc is no surface of genus one. -/
theorem not_isComponentGenus_disc : ¬ IsComponentGenus disc fun _ => 1 := by
  intro h
  obtain ⟨x⟩ : Nonempty disc.carrier := connectedSpace_disc.toNonempty
  have h1 := congrFun ((isComponentGenus_iff _ _).1 h) (ConnectedComponents.mk x)
  rw [genus_disc] at h1
  exact one_ne_zero h1

end Genus

end Published2.Bordism.ComponentsSanity
