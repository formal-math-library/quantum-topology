/-
The word problem of the orientable surface groups, uniform in the genus.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.WordProblem
import Canon.Surface.ConjugacyProblem.Proofs.ResidualFinite

/-!
# The word problem of surface groups

The generator `(i, a)` of the orientable surface group of genus `G` gets the number `2 i + a`.
The group of the one relator on numbered generators then contains the surface group as a retract,
so the search of `exists_partrec_wordProblem` halts on its words, surface groups being residually
finite.

* `NormalSurfaces.Conjugacy.exists_computable_isOne`: one computable function answers, for every
  genus, whether a word is trivial in the surface group.
-/

open Canon.SurfaceWord (orientableWord)
open scoped commutatorElement

namespace NormalSurfaces.Conjugacy

/-- The number of a generator of the surface group. -/
def letterIndex {G : ℕ} (x : Fin G × Fin 2) : ℕ := 2 * x.1 + x.2

/-- A word of the surface group in numbered generators. -/
def genWord {G : ℕ} (w : List ((Fin G × Fin 2) × Bool)) : GenWord :=
  w.map fun p => (letterIndex p.1, p.2)

/-- The product of commutators, in numbered generators. -/
def surfaceRelator (G : ℕ) : GenWord :=
  (List.range G).flatMap fun i =>
    [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]

theorem letterIndex_lt {G : ℕ} (x : Fin G × Fin 2) : letterIndex x < 2 * G := by
  have h₁ := x.1.isLt
  have h₂ := x.2.isLt
  rw [letterIndex]
  omega

/-- The numbered relator is the image of the product of commutators. -/
theorem mk_surfaceRelator (G : ℕ) :
    FreeGroup.mk (surfaceRelator G) = FreeGroup.map letterIndex (orientableWord G) := by
  have key : ∀ l : List ℕ, FreeGroup.mk (l.flatMap fun i =>
      [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) =
      (l.map fun i => ⁅FreeGroup.of (2 * i), FreeGroup.of (2 * i + 1)⁆).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons i t ih => rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, List.map_cons, List.prod_cons,
        commutatorElement_def]; rfl
  rw [surfaceRelator, key, orientableWord, map_list_prod, List.map_ofFn, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp [letterIndex, map_commutatorElement]

variable (G : ℕ)

/-- The group on numbered generators with the surface relator, onto the surface group. -/
noncomputable def toSurfaceGroup :
    wordGroup [surfaceRelator G] →* PresentedGroup {orientableWord G} :=
  PresentedGroup.toGroup (f := fun k =>
    if h : k / 2 < G then PresentedGroup.of (⟨k / 2, h⟩, (⟨k % 2, k.mod_lt two_pos⟩ : Fin 2))
    else 1) fun r hr => by
    obtain rfl : r = FreeGroup.map letterIndex (orientableWord G) := by
      simpa [relatorSet, mk_surfaceRelator] using hr
    rw [← MonoidHom.comp_apply]
    have h : ∀ x : Fin G × Fin 2, letterIndex x / 2 = x.1 ∧ letterIndex x % 2 = x.2 := fun x => by
      have := x.2.isLt
      rw [letterIndex]
      omega
    rw [show (FreeGroup.lift fun k => if h : k / 2 < G then
      PresentedGroup.of (rels := {orientableWord G})
        (⟨k / 2, h⟩, (⟨k % 2, k.mod_lt two_pos⟩ : Fin 2)) else 1).comp
      (FreeGroup.map letterIndex) = PresentedGroup.mk {orientableWord G} from
      FreeGroup.ext_hom _ _ fun x => by
        simp [(h x).1, (h x).2, PresentedGroup.of]]
    exact PresentedGroup.one_of_mem rfl

/-- The surface group into the group on numbered generators. -/
noncomputable def toWordGroup :
    PresentedGroup {orientableWord G} →* wordGroup [surfaceRelator G] :=
  PresentedGroup.toGroup (f := fun x => PresentedGroup.of (letterIndex x)) fun r hr => by
    obtain rfl := Set.mem_singleton_iff.1 hr
    rw [show FreeGroup.lift (fun x : Fin G × Fin 2 =>
      PresentedGroup.of (rels := relatorSet [surfaceRelator G]) (letterIndex x)) =
        (PresentedGroup.mk _).comp (FreeGroup.map letterIndex) from
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]]
    refine PresentedGroup.one_of_mem ?_
    simp [relatorSet, mk_surfaceRelator]

variable {G}

/-- A word goes to its numbered word. -/
theorem toWordGroup_mk (w : List ((Fin G × Fin 2) × Bool)) :
    toWordGroup G (PresentedGroup.mk _ (FreeGroup.mk w)) =
      wordVal [surfaceRelator G] (genWord w) := by
  rw [← MonoidHom.comp_apply, show (toWordGroup G).comp (PresentedGroup.mk _) =
    (PresentedGroup.mk _).comp (FreeGroup.map letterIndex) from
    FreeGroup.ext_hom _ _ fun x => rfl]
  simp [wordVal, genWord]

/-- The two maps retract the numbered group onto the surface group. -/
theorem toSurfaceGroup_toWordGroup (x : PresentedGroup {orientableWord G}) :
    toSurfaceGroup G (toWordGroup G x) = x := by
  suffices h : (toSurfaceGroup G).comp (toWordGroup G) = MonoidHom.id _ from DFunLike.congr_fun h x
  refine PresentedGroup.ext fun a => ?_
  have h₁ : letterIndex a / 2 = a.1 ∧ letterIndex a % 2 = a.2 := by
    have := a.2.isLt
    rw [letterIndex]
    omega
  simp [toWordGroup, toSurfaceGroup, h₁.1, h₁.2]

/-- A word in the first `2 G` numbered generators is the numbered word of a surface word. -/
theorem exists_genWord_eq {u : GenWord} (hu : ∀ p ∈ u, p.1 < 2 * G) :
    ∃ w : List ((Fin G × Fin 2) × Bool), genWord w = u := by
  refine ⟨u.pmap (fun p hp => ((⟨p.1 / 2, by omega⟩, ⟨p.1 % 2, p.1.mod_lt two_pos⟩), p.2))
    hu, ?_⟩
  rw [genWord, List.map_pmap]
  refine (List.pmap_congr_left (g := fun p _ => id p) _ fun p _ _ _ => ?_).trans
    ((List.pmap_eq_map hu).trans (List.map_id _))
  exact Prod.ext (Nat.div_add_mod p.1 2) rfl

/-- **The word problem of surface groups, uniform in the genus.** -/
theorem exists_computable_isOne :
    ∃ A : ℕ → GenWord → Bool, Computable₂ A ∧ ∀ G (w : List ((Fin G × Fin 2) × Bool)),
      A G (genWord w) = true ↔ PresentedGroup.mk {orientableWord G} (FreeGroup.mk w) = 1 := by
  obtain ⟨A, hA, hspec⟩ := exists_partrec_wordProblem
  let cut : ℕ → GenWord → GenWord := fun G u => u.filter fun p => decide (p.1 < 2 * G)
  have hone : ∀ G (w : List ((Fin G × Fin 2) × Bool)),
      wordVal [surfaceRelator G] (genWord w) = 1 ↔
        PresentedGroup.mk {orientableWord G} (FreeGroup.mk w) = 1 := fun G w => by
    rw [← toWordGroup_mk]
    exact ⟨fun h => by simpa [toSurfaceGroup_toWordGroup] using congrArg (toSurfaceGroup G) h,
      fun h => by rw [h, map_one]⟩
  have hdom : ∀ q : ℕ × GenWord, (A ([surfaceRelator q.1], cut q.1 q.2)).Dom := by
    rintro ⟨G, u⟩
    obtain ⟨w, hw⟩ := exists_genWord_eq (G := G) (u := cut G u)
      fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
    refine (hspec _ _).2 (or_iff_not_imp_left.2 fun hne => ?_)
    rw [← hw, hone] at hne
    have := residuallyFinite_orientableWord G
    obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
    refine ⟨_ ⧸ N.toSubgroup, inferInstance, Subgroup.finite_quotient_of_finiteIndex,
      (QuotientGroup.mk' N.toSubgroup).comp (toSurfaceGroup G), fun h => hN ?_⟩
    rw [← hw, ← toWordGroup_mk, MonoidHom.comp_apply, toSurfaceGroup_toWordGroup] at h
    exact (QuotientGroup.eq_one_iff _).1 h
  refine ⟨fun G u => (A ([surfaceRelator G], cut G u)).get (hdom (G, u)), ?_, fun G w => ?_⟩
  · have hrel : Primrec surfaceRelator := by
      have h2 : Primrec fun q : ℕ × ℕ => 2 * q.2 :=
        Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
      have h3 := Primrec.succ.comp h2
      exact Primrec.list_flatMap Primrec.list_range
        (Primrec.list_cons.comp (h2.pair (Primrec.const true)) (Primrec.list_cons.comp
          (h3.pair (Primrec.const true)) (Primrec.list_cons.comp (h2.pair (Primrec.const false))
            (Primrec.list_cons.comp (h3.pair (Primrec.const false))
              (Primrec.const []))))).to₂
    have hcut : Primrec₂ cut := by
      refine (Primrec.list_flatMap Primrec.snd (Primrec.cond (Primrec.nat_lt.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.fst.comp Primrec.fst))).decide
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])).to₂).of_eq
        fun q => ?_
      induction q.2 with
      | nil => rfl
      | cons x t ih =>
        simp_all only [cut, List.flatMap_cons, List.filter_cons]
        cases decide (x.1 < 2 * q.1) <;> rfl
    refine Partrec.of_eq (hA.comp (((Primrec.list_cons.comp (hrel.comp Primrec.fst)
      (Primrec.const [])).pair (hcut.comp Primrec.fst Primrec.snd)).to_comp)) fun q => ?_
    exact (Part.some_get (hdom q)).symm
  · have hw : cut G (genWord w) = genWord w := List.filter_eq_self.2 fun p hp => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
      simp [letterIndex_lt]
    rw [(hspec _ _).1 _ (Part.get_mem (hdom (G, genWord w))), hw, hone]

end NormalSurfaces.Conjugacy
