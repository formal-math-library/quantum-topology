/-
A marking of the double has a certificate.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Double.Marking

/-!
# Certificates exist

In a connected double every vertex is reached by a walk from the base, and every class of loops is
that of a closed walk.  So an isomorphism with a surface group is written by a certificate, whose
proofs of triviality exist as the words concerned are trivial.

* `backSteps`: walks backwards.
* `exists_walkEnd`: the vertices are reached.
* `wordVal_substWord_eq`: substituted words are read through a homomorphism.
* `exists_checksMarking`: the certificate of a marking.

This file contains lemmas and auxiliary definitions only.
-/

open Canon Set
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open FreeGroup (invRev)

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-- A walk backwards. -/
def backSteps (l : List EdgeStep) : List EdgeStep :=
  l.reverse.map fun g => (g.1, g.2.2, g.2.1)

theorem inCommonFace_symm {a b : ℕ} (h : inCommonFace c a b = true) :
    inCommonFace c b a = true := by
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 h
  exact inCommonFace_iff.2 ⟨hb, ha, m, hm, hbm, ham⟩

theorem walkEnd_cons {u v : SideLabel} {g : EdgeStep} {t : List EdgeStep} :
    walkEnd c u (g :: t) = some v ↔ inCommonFace c g.2.1 g.2.2 = true ∧
      labelVertex c g.1 g.2.1 = u ∧ walkEnd c (labelVertex c g.1 g.2.2) t = some v := by
  simp only [walkEnd, List.foldl_cons, stepFrom, Option.bind_some]
  by_cases h : inCommonFace c g.2.1 g.2.2 = true ∧ labelVertex c g.1 g.2.1 = u
  · simp [h.1, h.2]
  · have : (inCommonFace c g.2.1 g.2.2 && decide (labelVertex c g.1 g.2.1 = u)) = false := by
      simpa using h
    rw [this, cond_false, foldl_stepFrom_none]
    exact ⟨fun h' => absurd h' (by simp), fun h' => absurd ⟨h'.1, h'.2.1⟩ h⟩

theorem walkEnd_trans {u v w : SideLabel} : ∀ {l l' : List EdgeStep}, walkEnd c u l = some v →
    walkEnd c v l' = some w → walkEnd c u (l ++ l') = some w := by
  intro l l' h h'
  rw [walkEnd, List.foldl_append, show l.foldl (stepFrom c) (some u) = some v from h]
  exact h'

theorem walkEnd_backSteps : ∀ {l : List EdgeStep} {u v : SideLabel}, walkEnd c u l = some v →
    walkEnd c v (backSteps l) = some u
  | [], _, _, h => by obtain ⟨⟩ := h; rfl
  | g :: t, u, v, h => by
    obtain ⟨hg, hu, ht⟩ := walkEnd_cons.1 h
    rw [backSteps, List.reverse_cons, List.map_append]
    exact walkEnd_trans (walkEnd_backSteps ht)
      (walkEnd_cons.2 ⟨inCommonFace_symm hg, rfl, congrArg some hu⟩)

theorem stepVal_mul_back {g : EdgeStep} (hg : inCommonFace c g.2.1 g.2.2 = true) :
    stepVal c g * stepVal c (g.1, g.2.2, g.2.1) = 1 := by
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 hg
  have h1 := mem_faceLabels.2 ⟨ha, ham⟩
  rw [show g = (g.1, g.2.1, g.2.2) from rfl,
    stepVal_triangle hm g.1 h1 (mem_faceLabels.2 ⟨hb, hbm⟩) h1]
  exact mul_eq_left.1 (stepVal_triangle hm g.1 h1 h1 h1)

theorem prod_backSteps {u v : SideLabel} : ∀ {l : List EdgeStep}, walkEnd c u l = some v →
    ((backSteps l).map (stepVal c)).prod = ((l.map (stepVal c)).prod)⁻¹ := by
  intro l h
  induction l generalizing u with
  | nil => simp [backSteps]
  | cons g t ih =>
    obtain ⟨hg, -, ht⟩ := walkEnd_cons.1 h
    rw [backSteps, List.reverse_cons, List.map_append, List.map_append, List.prod_append]
    show ((backSteps t).map _).prod * _ = _
    rw [ih ht]
    simp [eq_inv_of_mul_eq_one_right (stepVal_mul_back hg)]

variable [PathConnectedSpace (ListedDouble c)]

/-- **Every vertex is reached from the base.** -/
theorem exists_walkEnd (k : Bool) {a : ℕ} (ha : inCommonFace c a a = true) :
    ∃ l, walkEnd c (baseVertex c) l = some (labelVertex c k a) := by
  classical
  let χ : SideLabel → ℤˣ := fun u => if ∃ l, walkEnd c (baseVertex c) l = some u then 1 else -1
  have hχ : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true →
      χ (labelVertex c g.1 g.2.1) = χ (labelVertex c g.1 g.2.2) := fun g hg => by
    refine if_congr ⟨fun ⟨l, hl⟩ => ⟨l ++ [g], ?_⟩, fun ⟨l, hl⟩ => ⟨l ++ backSteps [g], ?_⟩⟩
      rfl rfl
    · exact walkEnd_trans hl (walkEnd_cons.2 ⟨hg, rfl, rfl⟩)
    · exact walkEnd_trans hl (walkEnd_backSteps (walkEnd_cons.2 ⟨hg, rfl, rfl⟩))
  have h := map_stepTransport (1 : StepGroup c →* ℤˣ) 1 χ
    (fun g hg => by rw [hχ g hg]; simp)
    (pathFromBase (sideEmb c k ⟨_, labelPoint_mem_space ha⟩))
  have hside : sideEmb c k ⟨_, labelPoint_mem_space ha⟩ ∈ doubleSide _ _ k := doubleEmb_mem k _
  rw [pointVertex_basePoint, pointVertex_eq hside,
    (pointLabel_sideEmb k ha ⟨_, labelPoint_mem_space ha⟩ rfl).1] at h
  by_contra hno
  have h0 : χ (baseVertex c) = 1 := if_pos ⟨[], rfl⟩
  have h1 : χ (labelVertex c k a) = -1 := if_neg hno
  rw [h0, h1] at h
  simp at h

omit [PathConnectedSpace (ListedDouble c)] in
/-- The walks to the vertices give closed walks for the gauged steps. -/
theorem exists_closedWalk_gaugeHom (T : SideLabel → List EdgeStep)
    (hT : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true →
      walkEnd c (baseVertex c) (T (labelVertex c g.1 g.2.1)) = some (labelVertex c g.1 g.2.1))
    (y : StepGroup c) : ∃ l, walkEnd c (baseVertex c) l = some (baseVertex c) ∧
      (l.map (stepVal c)).prod = gaugeHom c (fun u => ((T u).map (stepVal c)).prod) y := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ y
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨[], rfl, by simp⟩
  | of m =>
    show ∃ l, _ ∧ _ = gaugeHom c _ (PresentedGroup.of m)
    by_cases hm : inCommonFace c (stepOf m).2.1 (stepOf m).2.2 = true ∧ stepCode (stepOf m) = m
    · obtain ⟨hg, hcode⟩ := hm
      have hb := hT ((stepOf m).1, (stepOf m).2.2, (stepOf m).2.1) (inCommonFace_symm hg)
      refine ⟨T (labelVertex c (stepOf m).1 (stepOf m).2.1) ++
        stepOf m :: backSteps (T (labelVertex c (stepOf m).1 (stepOf m).2.2)),
        walkEnd_trans (hT _ hg) (walkEnd_cons.2 ⟨hg, rfl, walkEnd_backSteps hb⟩), ?_⟩
      rw [show PresentedGroup.of m = stepVal c (stepOf m) by rw [stepVal, hcode],
        gaugeHom_stepVal _ hg, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
        prod_backSteps hb, mul_assoc]
    · refine ⟨[], rfl, ?_⟩
      have h0 : (inCommonFace c (stepOf m).2.1 (stepOf m).2.2 &&
          decide (stepCode (stepOf m) = m)) = false := by simpa using hm
      simp [gaugeHom, stepLift, PresentedGroup.toGroup.of, stepFun, h0]
  | inv_of m ih =>
    obtain ⟨l, h1, h2⟩ := ih
    exact ⟨backSteps l, walkEnd_backSteps h1, by rw [prod_backSteps h1, h2, map_inv, map_inv]⟩
  | mul x y ihx ihy =>
    obtain ⟨l, h1, h2⟩ := ihx
    obtain ⟨l', h1', h2'⟩ := ihy
    exact ⟨l ++ l', walkEnd_trans h1 h1',
      by rw [List.map_append, List.prod_append, h2, h2', map_mul, map_mul]⟩

/-- Every class is that of a closed walk at the base. -/
theorem exists_closedWalk (T : SideLabel → List EdgeStep)
    (hT : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true →
      walkEnd c (baseVertex c) (T (labelVertex c g.1 g.2.1)) = some (labelVertex c g.1 g.2.1))
    (hTb : T (baseVertex c) = []) (x : FundamentalGroup.Concat (ListedDouble c) (basePoint c)) :
    ∃ l, walkEnd c (baseVertex c) l = some (baseVertex c) ∧ walkClass c l = x := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective x.unop
  obtain rfl : x = FundamentalGroup.Concat.mk γ := MulOpposite.unop_injective hγ.symm
  obtain ⟨l, hl, hval⟩ := exists_closedWalk_gaugeHom T hT ((stepTransport c).toFun γ)
  refine ⟨l, hl, ?_⟩
  set q : SideLabel → StepGroup c := fun u => ((T u).map (stepVal c)).prod
  have := map_stepTransport (gaugeHom c q) (MonoidHom.id _) q
    (fun g hg => gaugeHom_stepVal _ hg) γ
  rw [pointVertex_basePoint, show q (baseVertex c) = 1 by simp [q, hTb], one_mul, inv_one,
    mul_one] at this
  rw [walkClass, hval, this]
  exact stepClass_stepTransport γ

omit [PathConnectedSpace (ListedDouble c)] in
/-- The place of a step in the tables is read back. -/
theorem stepIndex_spec {g : EdgeStep} (hg : inCommonFace c g.2.1 g.2.2 = true) :
    stepIndex c g < 2 * (c.1 + 1) * (c.1 + 1) ∧
      (stepIndex c g / (c.1 + 1) % 2 == 1, stepIndex c g / (c.1 + 1) / 2,
        stepIndex c g % (c.1 + 1)) = g := by
  obtain ⟨ha, hb, -⟩ := inCommonFace_iff.1 hg
  obtain ⟨k, a, b⟩ := g
  simp only [stepIndex] at *
  set i := 2 * a + bif k then 1 else 0
  have hi : i < 2 * (c.1 + 1) := by cases k <;> simp only [i, cond_true, cond_false] <;> omega
  have hdiv : (i * (c.1 + 1) + b) / (c.1 + 1) = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  refine ⟨?_, ?_⟩
  · calc i * (c.1 + 1) + b < (i + 1) * (c.1 + 1) := by rw [Nat.succ_mul]; omega
      _ ≤ 2 * (c.1 + 1) * (c.1 + 1) := Nat.mul_le_mul_right _ hi
  · rw [hdiv, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega : b < c.1 + 1)]
    cases k
    · simp [i]
    · simp [i]; omega

variable {A : ℕ → GenWord → Bool}

/-- Every element of a surface group has a word in the numbers of the generators. -/
theorem exists_word_eq {G : ℕ} (y : SurfaceGroup G) :
    ∃ u : GenWord, (∀ p ∈ u, p.1 < 2 * G) ∧ surfaceVal G u = y := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ y
  exact ⟨genWord x.toWord, fun p hp => by
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 hp
    exact letterIndex_lt p'.1, (surfaceVal_genWord _).trans (by rw [FreeGroup.mk_toWord])⟩

/-- Substituted words are read through a homomorphism with their values on the generators. -/
theorem wordVal_substWord_eq {G : ℕ} (R h : List GenWord) (Φ : SurfaceGroup G →* wordGroup R)
    (hgen : ∀ k < 2 * G, wordVal R (h.getD k []) = Φ (surfaceVal G [(k, true)])) (u : GenWord)
    (hu : ∀ p ∈ u, p.1 < 2 * G) : wordVal R (substWord h u) = Φ (surfaceVal G u) := by
  induction u with
  | nil => simp [substWord, wordVal, ← FreeGroup.one_eq_mk]
  | cons p t ih =>
    have hp := hgen p.1 (hu p List.mem_cons_self)
    rw [show substWord h (p :: t) = (bif p.2 then h.getD p.1 [] else invRev (h.getD p.1 [])) ++
        substWord h t from List.flatMap_cons, ← List.singleton_append, surfaceVal_append, map_mul,
      ← ih fun p hp => hu p (List.mem_cons_of_mem _ hp)]
    obtain ⟨k, _ | _⟩ := p
    · rw [show [(k, false)] = invRev [(k, true)] from rfl, surfaceVal_invRev, map_inv, ← hp]
      simp [wordVal, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    · rw [← hp]
      simp [wordVal, ← FreeGroup.mul_mk]

/-- Chosen walks to the vertices, none to the base. -/
theorem exists_treeWalks : ∃ T : SideLabel → List EdgeStep, T (baseVertex c) = [] ∧
    ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true →
      walkEnd c (baseVertex c) (T (labelVertex c g.1 g.2.1)) =
        some (labelVertex c g.1 g.2.1) := by
  classical
  let T : SideLabel → List EdgeStep := fun u =>
    if h : u ≠ baseVertex c ∧ ∃ l, walkEnd c (baseVertex c) l = some u then h.2.choose else []
  have hT : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true →
      walkEnd c (baseVertex c) (T (labelVertex c g.1 g.2.1)) =
        some (labelVertex c g.1 g.2.1) := fun g hg => by
    simp only [T]
    split_ifs with h
    · exact h.2.choose_spec
    · by_cases hu : labelVertex c g.1 g.2.1 = baseVertex c
      · rw [hu]; rfl
      · exact absurd ⟨hu, exists_walkEnd _ (inCommonFace_self hg).1⟩ h
  exact ⟨T, dif_neg fun h => h.1 rfl, hT⟩

/-- On a closed walk at the base the images of the steps multiply to its class. -/
theorem surfaceVal_stepsImage_eq {G : ℕ}
    (e : SurfaceGroup G ≃* FundamentalGroup.Concat (ListedDouble c) (basePoint c)) {z : DoubleCert}
    {T : SideLabel → List EdgeStep} (hTb : T (baseVertex c) = [])
    (hsval : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true → surfaceVal G (stepImage c z g) =
      e.symm (stepClass c (gaugeHom c (fun u => ((T u).map (stepVal c)).prod) (stepVal c g))))
    {l : List EdgeStep} (hl : walkEnd c (baseVertex c) l = some (baseVertex c)) :
    surfaceVal G (stepsImage c z l) = e.symm (walkClass c l) := by
  set q : SideLabel → StepGroup c := fun u => ((T u).map (stepVal c)).prod
  have hall' := inCommonFace_of_walk hl
  have hprod : ∀ l : List EdgeStep, (∀ g ∈ l, inCommonFace c g.2.1 g.2.2 = true) →
      surfaceVal G (stepsImage c z l) =
        e.symm (stepClass c (gaugeHom c q (l.map (stepVal c)).prod)) := fun l hl =>
    (surfaceVal_stepsImage ((e.symm.toMonoidHom.comp (stepClass c)).comp (gaugeHom c q))
      (fun g hg => (hsval g hg).symm) hl).symm
  have hfix : gaugeHom c q (l.map (stepVal c)).prod = (l.map (stepVal c)).prod := by
    rw [map_list_prod, List.map_map]
    refine (congrArg List.prod (List.map_congr_left fun g hg =>
      gaugeHom_stepVal q (hall' g hg))).trans ?_
    rw [prod_gauge_walk (stepVal c) q l _ _ hl, show q (baseVertex c) = 1 by simp [q, hTb]]
    simp
  rw [hprod l hall', hfix]
  rfl

/-- The table of walks is read back. -/
theorem treeWalk_eq_of_table {z : DoubleCert} {T : SideLabel → List EdgeStep} {n : ℕ}
    (hz : z.1.2.2 = (List.range (2 * n)).map fun i => T (i % 2 == 1, i / 2)) {u : SideLabel}
    (hu : u.2 < n) : treeWalk z u = T u := by
  obtain ⟨k, a⟩ := u
  have : 2 * a + (bif k then 1 else 0) < 2 * n := by cases k <;> simp <;> omega
  simp only [treeWalk, hz, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range this, Option.map_some, Option.getD_some]
  cases k
  · simp
  · simp; congr; omega

/-- The letters of the relator are generators. -/
theorem lt_of_mem_surfaceRelator {G : ℕ} {p : ℕ × Bool} (hp : p ∈ surfaceRelator G) :
    p.1 < 2 * G := by
  simp only [surfaceRelator, List.mem_flatMap, List.mem_range] at hp
  obtain ⟨i, hi, hp⟩ := hp
  fin_cases hp <;> simp <;> omega

/-- **A marking of the double has a certificate.** -/
theorem exists_checksMarking (hA : IsWordTest A) {G : ℕ}
    (e : SurfaceGroup G ≃* FundamentalGroup.Concat (ListedDouble c) (basePoint c))
    (Z : List (List ℕ)) : ∃ z : DoubleCert, checksMarking A c z = true ∧ z.2.2.1 = Z := by
  classical
  set n := c.1 + 1
  let R := stepRelators c
  obtain ⟨T, hTb, hT⟩ := exists_treeWalks (c := c)
  let q : SideLabel → StepGroup c := fun u => ((T u).map (stepVal c)).prod
  let H := (stepTransport c).loopHom (basePoint c)
  have hH : ∀ {l}, walkEnd c (baseVertex c) l = some (baseVertex c) →
      H (walkClass c l) = (l.map (stepVal c)).prod := fun hl => by
    rw [loopHom_walkClass hl, vertexPathVal_baseVertex, one_mul, inv_one, mul_one]
  -- closed walks for the gauged elements
  have hrange := exists_closedWalk_gaugeHom T hT
  have hgen := exists_closedWalk T hT hTb
  choose L hL hLx using hgen
  let gens := (List.range (2 * G)).map fun k => L (e (surfaceVal G [(k, true)]))
  have hgens : ∀ k < 2 * G, gens.getD k [] = L (e (surfaceVal G [(k, true)])) := fun k hk => by
    simp [gens, List.getD_eq_getElem?_getD, hk]
  choose word hlt hval using exists_word_eq (G := G)
  let img : EdgeStep → GenWord := fun g => word (e.symm (stepClass c (gaugeHom c q (stepVal c g))))
  let stepAt : ℕ → EdgeStep := fun i => (i / n % 2 == 1, i / n / 2, i % n)
  let images := (List.range (2 * n * n)).map fun i => img (stepAt i)
  let trees := (List.range (2 * n)).map fun i => T (i % 2 == 1, i / 2)
  let z₀ : DoubleCert := ((G, gens, trees), images, Z, [])
  have hidx : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true →
      stepIndex c g < 2 * n * n ∧ stepAt (stepIndex c g) = g := fun g hg => stepIndex_spec hg
  have htree : ∀ u : SideLabel, u.2 ≤ c.1 → treeWalk z₀ u = T u := fun u hu =>
    treeWalk_eq_of_table rfl (Nat.lt_succ_of_le hu)
  have himg : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true → stepImage c z₀ g = img g :=
    fun g hg => by
      simp [stepImage, z₀, images, List.getD_eq_getElem?_getD, (hidx g hg).1, (hidx g hg).2]
  have hbase : (baseVertex c).2 ≤ c.1 :=
    (inCommonFace_iff.1 (inCommonFace_baseLabel (c := c))).1
  -- substitution reads the marking
  have hsub : ∀ u : GenWord, (∀ p ∈ u, p.1 < 2 * G) →
      wordVal R (substWord (markingWords z₀) u) = H (e (surfaceVal G u)) :=
    fun u hu => wordVal_substWord_eq R _ (H.comp e.toMonoidHom) (fun k hk => by
      rw [show (markingWords z₀).getD k [] = stepsWord (gens.getD k []) by
          simp [markingWords, z₀, gens, List.getD_eq_getElem?_getD, hk],
        wordVal_stepsWord, hgens _ hk, ← hH (hL _), hLx]
      rfl) u hu
  have hrel : wordVal R (substWord (markingWords z₀) (surfaceRelator G)) = 1 := by
    rw [hsub _ fun _ => lt_of_mem_surfaceRelator]
    rw [surfaceVal, show wordVal [surfaceRelator G] (surfaceRelator G) = 1 from
      PresentedGroup.one_of_mem (List.mem_map.2 ⟨_, List.mem_singleton_self _, rfl⟩), map_one,
      map_one, map_one]
  have hdefect : ∀ g ∈ allSteps c, wordVal R (stepDefect c z₀ g) = 1 := fun g hg => by
    obtain ⟨k, a, b⟩ := g
    have hf : inCommonFace c a b = true := mem_allSteps.1 hg
    obtain ⟨ha, hb, -⟩ := inCommonFace_iff.1 hf
    obtain ⟨l, hl, hlval⟩ := hrange (stepVal c (k, a, b))
    have h1 : H (e (surfaceVal G (img (k, a, b)))) = gaugeHom c q (stepVal c (k, a, b)) := by
      rw [hval, MulEquiv.apply_symm_apply, ← hlval]
      exact hH hl
    simp only [stepDefect, himg (k, a, b) hf, htree (labelVertex c k a) ha,
      htree (labelVertex c k b) hb, wordVal, ← FreeGroup.mul_mk, map_mul, ← FreeGroup.inv_mk,
      map_inv, mul_inv_eq_one]
    refine ((hsub _ (hlt _)).trans h1).trans ?_
    show _ = wordVal R (stepsWord _) * (wordVal R (stepsWord _))⁻¹
    simp [wordVal_stepsWord, gaugeHom_stepVal (g := (k, a, b)) _ hf, q, R]
  choose! P hP using fun w (h : wordVal R w = 1) => exists_showsTrivial h
  let z : DoubleCert := ((G, gens, trees), images, Z,
    P (substWord (markingWords z₀) (surfaceRelator G)) ::
      (List.range (2 * n * n)).map fun i => P (stepDefect c z₀ (stepAt i)))
  refine ⟨z, ?_, rfl⟩
  have hall : ∀ {g}, g ∈ allSteps c → inCommonFace c g.2.1 g.2.2 = true := mem_allSteps.1
  have hz : ∀ g, stepImage c z g = stepImage c z₀ g := fun _ => rfl
  have hsval : ∀ g, inCommonFace c g.2.1 g.2.2 = true →
      surfaceVal G (stepImage c z g) = e.symm (stepClass c (gaugeHom c q (stepVal c g))) :=
    fun g hg => by rw [hz, himg g hg, hval]
  simp only [checksMarking, checksWalks, respectsSteps, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', sameVal_iff hA]
  refine ⟨⟨⟨⟨⟨⟨⟨(htree _ hbase).trans hTb, fun g hg => ?_⟩, by simp [z, gens]⟩, fun l hl => ?_⟩,
    ⟨fun g hg p hp => ?_, fun m hm k _ a ha b hb d hd => ?_⟩, fun g hg => ?_⟩,
    fun k hk => ?_⟩, hP _ hrel⟩, fun g hg => ?_⟩
  · have hu : (labelVertex c g.1 g.2.1).2 ≤ c.1 := (inCommonFace_iff.1 (hall hg)).1
    rw [show treeWalk z _ = treeWalk z₀ _ from rfl, htree _ hu]
    exact hT g (hall hg)
  · simp only [z, gens, List.mem_map, List.mem_range] at hl
    obtain ⟨k, -, rfl⟩ := hl
    exact hL _
  · rw [hz, himg g (hall hg)] at hp
    simpa [z] using hlt _ p hp
  · have hf : ∀ {x y}, x ∈ faceLabels c m → y ∈ faceLabels c m → inCommonFace c x y = true :=
      fun hx hy => inCommonFace_iff.2 ⟨(mem_faceLabels.1 hx).1, (mem_faceLabels.1 hy).1, m, hm,
        (mem_faceLabels.1 hx).2, (mem_faceLabels.1 hy).2⟩
    show surfaceVal G _ = surfaceVal G _
    rw [surfaceVal_append, hsval (k, a, b) (hf ha hb), hsval (k, b, d) (hf hb hd),
      hsval (k, a, d) (hf ha hd), ← map_mul, ← map_mul, ← map_mul, stepVal_triangle hm k ha hb hd]
  · obtain ⟨k, a, b⟩ := g
    have hf := hall hg
    cases hs : isShared c a b
    · exact .inl rfl
    refine .inr ?_
    show surfaceVal G _ = surfaceVal G _
    rw [hsval (true, a, b) hf, hsval (false, a, b) hf, stepVal_shared hf hs true false]
  · show surfaceVal G (stepsImage c z (gens.getD k [])) = surfaceVal G [(k, true)]
    rw [hgens k hk, surfaceVal_stepsImage_eq e hTb hsval (hL _), hLx, MulEquiv.symm_apply_apply]
  · obtain ⟨h1, h2⟩ := hidx g (hall hg)
    have : z.2.2.2.getD (stepIndex c g + 1) [] = P (stepDefect c z₀ g) := by
      simp [z, List.getD_eq_getElem?_getD, h1, h2]
    rw [this]
    exact hP _ (hdefect g hg)

end NormalSurfaces.Conjugacy
