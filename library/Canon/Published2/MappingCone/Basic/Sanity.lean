/-
Tests for the reduced mapping cone.
-/
import Canon.AlgebraicTopology.Spectrum.MappingCone
import Canon.Published2.MappingCone.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for the reduced mapping cone

* The reduced mapping cone of the map from two points to one point is a circle, that of the identity
  of a point is a point, and that of the identity of any based space is path connected.
* The reduced mapping cone of a map to a point is the reduced suspension, and that of an identity is
  the reduced cone.
* The levels of the mapping cone of a morphism of spectra are the reduced mapping cones of the maps
  at the levels.  There the interval has base point 0.
-/

namespace Published2.MappingCone.BasicSanity

open CategoryTheory unitInterval

universe u

/-- The reduced mapping cone is the library's homotopy cofibre. -/
theorem reducedMappingCone_eq {X Y : PointedTopCat.{u}} (f : X ⟶ Y) :
    reducedMappingCone f = PointedTopCat.homotopyCofiber f :=
  rfl

/-! ### The map from two points to one point -/

variable (f : PointedTopCat.of Bool false ⟶ PointedTopCat.of PUnit.{1} PUnit.unit)

/-- The map that winds the segment over `true` once around the circle and is constant elsewhere. -/
noncomputable def wind : C(Quot (PointedTopCat.HomotopyCofiberRel f), Circle) :=
  ⟨Quot.lift (Sum.elim (fun p : Bool × I => Circle.exp (2 * Real.pi * (cond p.1 1 0 * p.2)))
      fun _ => 1) (by
    rintro _ _ (x | x | t)
    · change Circle.exp (2 * Real.pi * (cond x 1 0 * (0 : I))) = 1
      simp
    · change Circle.exp (2 * Real.pi * (cond x 1 0 * (1 : I))) = 1
      cases (x : Bool) <;> simp
    · change Circle.exp (2 * Real.pi * (cond false 1 0 * t)) = 1
      simp),
    continuous_quot_lift _ (Continuous.sumElim (Circle.exp.continuous.comp (continuous_const.mul
      (((continuous_of_discreteTopology (f := fun b : Bool => cond b (1 : ℝ) 0)).comp
        continuous_fst).mul (continuous_subtype_val.comp continuous_snd)))) continuous_const)⟩

/-- The value of the winding map on the segment over `true`. -/
theorem wind_true (t : I) :
    wind f (Quot.mk _ (.inl (true, t))) = Circle.exp (2 * Real.pi * t) := by
  change Circle.exp (2 * Real.pi * (cond true 1 0 * t)) = _
  simp

/-- The value of the winding map at the base point. -/
theorem wind_base : wind f (Quot.mk _ (.inr PUnit.unit)) = Circle.exp (2 * Real.pi * (0 : I)) := by
  change 1 = _
  simp

/-- Every point of the cone is the base point or an inner point of the segment over `true`. -/
theorem eq_base_or (q : Quot (PointedTopCat.HomotopyCofiberRel f)) :
    q = Quot.mk _ (.inr PUnit.unit) ∨
      ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ q = Quot.mk _ (.inl (true, t)) := by
  obtain ⟨⟨b, t⟩ | ⟨⟩, rfl⟩ := Quot.mk_surjective q
  · cases b
    · exact .inl (Quot.sound (.basepoint t))
    · rcases t.2.1.eq_or_lt with h | h0
      · obtain rfl : t = 0 := Subtype.ext h.symm
        exact .inl (Quot.sound (.base _))
      · rcases t.2.2.eq_or_lt with h | h1
        · obtain rfl : t = 1 := Subtype.ext h
          exact .inl (Quot.sound (.apex _))
        · exact .inr ⟨t, h0, h1, rfl⟩
  · exact .inl rfl

/-- The winding map is injective. -/
theorem injective_wind : Function.Injective (wind f) := by
  have key (s t : I) (hs : 0 < (s : ℝ)) (hs' : (s : ℝ) < 1) (ht : 0 ≤ (t : ℝ)) (ht' : (t : ℝ) < 1)
      (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t)) : s = t := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : (s : ℝ) = t + m := by
      have := Real.two_pi_pos
      have : 2 * Real.pi * (s - t - m) = 0 := by linear_combination hm
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have h2 : m = 0 := by
      have : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have h3 : -1 < m := by exact_mod_cast this.1
      have h4 : m < 1 := by exact_mod_cast this.2
      omega
    exact Subtype.ext (by simpa [h2] using h1)
  intro p q h
  rcases eq_base_or f p with rfl | ⟨s, hs, hs', rfl⟩ <;>
    rcases eq_base_or f q with rfl | ⟨t, ht, ht', rfl⟩
  · rfl
  · rw [wind_true, wind_base] at h
    exact absurd (congrArg Subtype.val (key t 0 ht ht' (by simp) (by simp) h.symm)) ht.ne'
  · rw [wind_true, wind_base] at h
    exact absurd (congrArg Subtype.val (key s 0 hs hs' (by simp) (by simp) h)) hs.ne'
  · rw [wind_true, wind_true] at h
    rw [key s t hs hs' ht.le ht' h]

/-- The winding map is surjective. -/
theorem surjective_wind : Function.Surjective (wind f) := by
  intro z
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine ⟨Quot.mk _ (.inl (true, ⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _,
    (Int.fract_lt_one _).le⟩)), ?_⟩
  rw [wind_true, Circle.exp_eq_exp]
  refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
  have := Real.pi_ne_zero
  change 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) = _
  rw [← Int.self_sub_floor]
  push_cast
  field_simp
  ring

/-- The reduced mapping cone of the map from two points to one point is a circle. -/
theorem nonempty_homeomorph_circle : Nonempty ((reducedMappingCone f).right ≃ₜ Circle) := by
  have : CompactSpace ((PointedTopCat.of Bool false).right × I ⊕
      (PointedTopCat.of PUnit.{1} PUnit.unit).right) :=
    inferInstanceAs (CompactSpace (Bool × I ⊕ PUnit.{1}))
  have : CompactSpace (reducedMappingCone f).right := Quot.compactSpace
  let w : C((reducedMappingCone f).right, Circle) := wind f
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective w ⟨injective_wind f, surjective_wind f⟩) w.continuous⟩

/-! ### Identity maps -/

/-- The reduced mapping cone of the identity of a point is a point. -/
theorem subsingleton_reducedMappingCone_id :
    Subsingleton (reducedMappingCone (𝟙 (PointedTopCat.of PUnit.{1} PUnit.unit))).right := by
  refine subsingleton_of_forall_eq (Quot.mk _ (.inr PUnit.unit)) fun q => ?_
  obtain ⟨⟨⟨⟩, t⟩ | ⟨⟩, rfl⟩ := Quot.mk_surjective q
  · exact Quot.sound (.basepoint t)
  · rfl

/-- The reduced mapping cone of an identity map is path connected: every point is joined to the apex
by the segment through it. -/
theorem pathConnectedSpace_reducedMappingCone_id (X : PointedTopCat.{u}) :
    PathConnectedSpace (reducedMappingCone (𝟙 X)).right := by
  let R := PointedTopCat.HomotopyCofiberRel (𝟙 X)
  have h (x : X.right) (s : I) : Joined (Quot.mk R (.inl (x, s))) (Quot.mk R (.inr X.pt)) :=
    ⟨⟨⟨fun r => Quot.mk R (.inl (x, max s r)), continuous_quot_mk.comp (continuous_inl.comp
      (continuous_const.prodMk (continuous_const.max continuous_id)))⟩,
      congrArg (fun r => Quot.mk R (.inl (x, r))) (max_eq_left unitInterval.nonneg'),
      (congrArg (fun r => Quot.mk R (.inl (x, r))) (max_eq_right unitInterval.le_one')).trans
        (Quot.sound (.apex x))⟩⟩
  have h' (q : Quot R) : Joined q (Quot.mk R (.inr X.pt)) := by
    obtain ⟨⟨x, s⟩ | x, rfl⟩ := Quot.mk_surjective q
    · exact h x s
    · have e : Quot.mk R (.inl (x, 0)) = Quot.mk R (.inr x) := Quot.sound (.base x)
      exact e ▸ h x 0
  exact ⟨⟨Quot.mk R (.inr X.pt)⟩, fun p q => (h' p).trans (h' q).symm⟩

/-! ### Suspensions, cones and spectra -/

/-- The reduced mapping cone of a map to a point is the reduced suspension. -/
theorem nonempty_iso_suspension {X : PointedTopCat.{u}} (f : X ⟶ PointedTopCat.of PUnit ⟨⟩) :
    Nonempty (reducedMappingCone f ≅ PointedTopCat.suspension.obj X) := by
  let R := PointedTopCat.HomotopyCofiberRel f
  have h : ∀ p : X.right × I, PointedTopCat.SuspensionCollapsed X.pt p →
      Quot.mk R (.inl p) = Quot.mk R (.inr ⟨⟩) := by
    rintro ⟨_, _⟩ (rfl | rfl | rfl)
    exacts [Quot.sound (.basepoint _), Quot.sound (.base _), Quot.sound (.apex _)]
  exact ⟨⟨PointedTopCat.homotopyCofiber.toSuspension f,
    Under.homMk (TopCat.ofHom ⟨Quot.lift (fun p => Quot.mk R (.inl p)) fun p q hpq =>
      (h p hpq.1).trans (h q hpq.2).symm, continuous_quot_lift _
        (continuous_quot_mk.comp continuous_inl)⟩) (by ext ⟨⟩; exact h _ (.inl rfl)),
    by ext ⟨p | ⟨⟩⟩; exacts [rfl, h _ (.inl rfl)], by ext ⟨p⟩; rfl⟩⟩

/-- The reduced mapping cone of the identity is the reduced cone `X ∧ [0, 1]`. -/
theorem nonempty_iso_smashProduct (X : PointedTopCat.{u}) :
    Nonempty (reducedMappingCone (𝟙 X) ≅
      .of (SmashProduct X.pt (1 : I)) (SmashProduct.base _ _)) := by
  let R := PointedTopCat.HomotopyCofiberRel (𝟙 X)
  have h : ∀ p : X.right × I, p.1 = X.pt ∨ p.2 = 1 →
      Quot.mk R (.inl p) = Quot.mk R (.inr X.pt) := by
    rintro ⟨x, t⟩ (rfl | rfl)
    exacts [Quot.sound (.basepoint t), Quot.sound (.apex x)]
  let e : Quot R ≃ₜ SmashProduct X.pt (1 : I) :=
    { toFun := Quot.lift (Sum.elim (Quot.mk _) fun x => Quot.mk _ (x, 0)) (by
        rintro _ _ (x | x | t)
        exacts [rfl, Quot.sound ⟨.inr rfl, .inl rfl⟩, Quot.sound ⟨.inl rfl, .inl rfl⟩])
      invFun := Quot.lift (fun p => Quot.mk R (.inl p)) fun p q hpq =>
        (h p hpq.1).trans (h q hpq.2).symm
      left_inv := by
        rintro ⟨p | x⟩
        exacts [rfl, Quot.sound (.base x)]
      right_inv := by
        rintro ⟨p⟩
        rfl
      continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2
        ⟨continuous_quot_mk, continuous_quot_mk.comp (by fun_prop)⟩)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_inl) }
  exact ⟨Under.isoMk (TopCat.isoOfHomeo e) (by ext; exact Quot.sound ⟨.inl rfl, .inl rfl⟩)⟩

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)} [∀ n, LocallyCompactSpace (G n)]

/-- The levels of the mapping cone of a morphism of spectra, where the interval has base point 0,
are the reduced mapping cones of the maps at the levels. -/
theorem nonempty_iso_cone {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (n : ℕ) :
    Nonempty (reducedMappingCone (X := .of (X.X n) (X.base n)) (Y := .of (Y.X n) (Y.base n))
        (Under.homMk (TopCat.ofHom ⟨f.f n, f.continuous_f n⟩) (by ext; exact f.f_base n)) ≅
      .of ((MatrixGroupSpectrum.cone f).X n) ((MatrixGroupSpectrum.cone f).base n)) := by
  let F : PointedTopCat.of (X.X n) (X.base n) ⟶ .of (Y.X n) (Y.base n) :=
    Under.homMk (TopCat.ofHom ⟨f.f n, f.continuous_f n⟩) (by ext; exact f.f_base n)
  let R := PointedTopCat.HomotopyCofiberRel F
  let e : Quot R ≃ₜ Quot (MatrixGroupSpectrum.coneRel f n) :=
    { toFun := Quot.map (Sum.map (fun p => (σ p.2, p.1)) id) (by
        rintro _ _ (x | x | t)
        exacts [⟨σ 0, x, rfl, .inl ⟨symm_zero, rfl⟩⟩, ⟨σ 1, x, rfl, .inr ⟨.inl symm_one, rfl⟩⟩,
          ⟨σ t, _, rfl, .inr ⟨.inr rfl, rfl⟩⟩])
      invFun := Quot.map (Sum.map (fun p => (p.2, σ p.1)) id) (by
        rintro _ _ ⟨t, x, rfl, ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩
        exacts [(congrArg (fun t => R (.inl (x, t)) _) symm_one).mpr (.base (f := F) x),
          (congrArg (fun t => R (.inl (x, t)) _) symm_zero).mpr (.apex (f := F) x),
          .basepoint (σ t)])
      left_inv := by
        rintro ⟨⟨x, t⟩ | y⟩
        exacts [congrArg (fun t => Quot.mk R (.inl (x, t))) (symm_symm t), rfl]
      right_inv := by
        rintro ⟨⟨t, x⟩ | y⟩
        exacts [congrArg (fun t => Quot.mk (MatrixGroupSpectrum.coneRel f n) (.inl (t, x)))
          (symm_symm t), rfl]
      continuous_toFun := continuous_quot_map _ (by fun_prop)
      continuous_invFun := continuous_quot_map _ (by fun_prop) }
  exact ⟨Under.isoMk (TopCat.isoOfHomeo e) (by ext; rfl)⟩

end Published2.MappingCone.BasicSanity
