import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Split
import Canon.RepresentationTheory.Categorification.KLR.HullGrading
import Canon.RepresentationTheory.Categorification.KLR.Prelude
import Canon.RepresentationTheory.Categorification.KLR.GradedDirectSum
import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic


noncomputable section

open CategoryTheory TensorProduct QuiverHecke

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]


namespace GradedKlrModule

variable {ν : I →₀ ℕ}

theorem exists_mem_grading_of_surjective {M N : G.GradedKlrModule k ν} (e : M ⟶ N)
    (he : Function.Surjective e.hom) {d : ℤ} {y : N.carrier} (hy : y ∈ N.grading d) :
    ∃ x ∈ M.grading d, e.hom x = y := by
  obtain ⟨cM, hM0, hM1, hM2⟩ := exists_component_mem M d
  obtain ⟨cN, -, hN1, hN2⟩ := exists_component_mem N d
  have hcomm : ∀ z : M.carrier, e.hom (cM z) = cN (e.hom z) := by
    intro z
    have hz : z ∈ ⨆ j, M.grading j := by rw [M.isInternal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction M.grading
      (motive := fun z => e.hom (cM z) = cN (e.hom z)) hz (fun j w hw => ?_)
      (by rw [map_zero, map_zero, map_zero]) (fun w w' hw hw' => ?_)
    · by_cases hj : j = d
      · subst hj
        rw [hM1 w hw, hN1 _ (e.map_mem _ _ hw)]
      · rw [hM2 j hj w hw, map_zero, hN2 j hj _ (e.map_mem _ _ hw)]
    · rw [map_add, map_add, hw, hw', map_add, map_add]
  obtain ⟨x, rfl⟩ := he y
  exact ⟨cM x, hM0 x, (hcomm x).trans (hN1 _ hy)⟩

end GradedKlrModule

namespace GradedKlrPairModule

variable {ν ν' : I →₀ ℕ}

theorem exists_mem_grading_of_surjective {M N : G.GradedKlrPairModule k ν ν'} (e : M ⟶ N)
    (he : Function.Surjective e.hom) {d : ℤ} {y : N.carrier} (hy : y ∈ N.grading d) :
    ∃ x ∈ M.grading d, e.hom x = y := by
  obtain ⟨cM, hM0, hM1, hM2⟩ := exists_component_mem M d
  obtain ⟨cN, -, hN1, hN2⟩ := exists_component_mem N d
  have hcomm : ∀ z : M.carrier, e.hom (cM z) = cN (e.hom z) := by
    intro z
    have hz : z ∈ ⨆ j, M.grading j := by rw [M.isInternal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction M.grading
      (motive := fun z => e.hom (cM z) = cN (e.hom z)) hz (fun j w hw => ?_)
      (by rw [map_zero, map_zero, map_zero]) (fun w w' hw hw' => ?_)
    · by_cases hj : j = d
      · subst hj
        rw [hM1 w hw, hN1 _ (e.map_mem _ _ hw)]
      · rw [hM2 j hj w hw, map_zero, hN2 j hj _ (e.map_mem _ _ hw)]
    · rw [map_add, map_add, hw, hw', map_add, map_add]
  obtain ⟨x, rfl⟩ := he y
  exact ⟨cM x, hM0 x, (hcomm x).trans (hN1 _ hy)⟩

theorem smul_left_mem (M : G.GradedKlrPairModule k ν ν') {e c : ℤ} {r : G.KlrHull k ν.degree}
    (hr : r ∈ G.klrGradedPart k ν.degree e) {x : M.carrier} (hx : x ∈ M.grading c) :
    (r ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) • x ∈ M.grading (c + e) := by
  induction hr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [← hl]
    clear hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, add_zero]
      rw [show (1 : G.KlrHull k ν.degree) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree) = 1 from rfl,
        one_smul]
      exact hx
    | cons g l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have h1 : ∀ r₁ r₂ : G.KlrHull k ν.degree, (r₁ * r₂) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree) =
          (r₁ ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) * (r₂ ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) :=
        fun r₁ r₂ => by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [h1, mul_smul]
      have := M.genL_smul_mem g _ _ ih
      rwa [show c + (l.map G.klrDegree).sum + G.klrDegree g =
        c + (G.klrDegree g + (l.map G.klrDegree).sum) by ring] at this
  | zero =>
    have h0 : ((0 : G.KlrHull k ν.degree) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) • x = 0 := by
      rw [zero_tmul]; exact zero_smul (G.KlrPairHull k ν ν') x
    rw [h0]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_tmul, add_smul]; exact add_mem hy hz
  | smul a y _ hy => rw [← smul_tmul', smul_assoc]; exact Submodule.smul_mem _ a hy

theorem smul_right_mem (M : G.GradedKlrPairModule k ν ν') {f c : ℤ} {s : G.KlrHull k ν'.degree}
    (hs : s ∈ G.klrGradedPart k ν'.degree f) {x : M.carrier} (hx : x ∈ M.grading c) :
    ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] s) • x ∈ M.grading (c + f) := by
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [← hl]
    clear hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, add_zero]
      rw [show (1 : G.KlrHull k ν.degree) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree) = 1 from rfl,
        one_smul]
      exact hx
    | cons g l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have h1 : ∀ s₁ s₂ : G.KlrHull k ν'.degree, (1 : G.KlrHull k ν.degree) ⊗ₜ[k] (s₁ * s₂) =
          ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] s₁) * ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] s₂) :=
        fun s₁ s₂ => by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [h1, mul_smul]
      have := M.genR_smul_mem g _ _ ih
      rwa [show c + (l.map G.klrDegree).sum + G.klrDegree g =
        c + (G.klrDegree g + (l.map G.klrDegree).sum) by ring] at this
  | zero =>
    have h0 : ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] (0 : G.KlrHull k ν'.degree)) • x = 0 := by
      rw [tmul_zero]; exact zero_smul (G.KlrPairHull k ν ν') x
    rw [h0]; exact zero_mem _
  | add y z _ _ hy hz => rw [tmul_add, add_smul]; exact add_mem hy hz
  | smul a y _ hy => rw [tmul_smul, smul_assoc]; exact Submodule.smul_mem _ a hy

theorem smul_tmul_mem (M : G.GradedKlrPairModule k ν ν') {e f c : ℤ}
    {r : G.KlrHull k ν.degree} {s : G.KlrHull k ν'.degree} (hr : r ∈ G.klrGradedPart k ν.degree e)
    (hs : s ∈ G.klrGradedPart k ν'.degree f) {x : M.carrier} (hx : x ∈ M.grading c) :
    (r ⊗ₜ[k] s) • x ∈ M.grading (c + e + f) := by
  have h : r ⊗ₜ[k] s = (r ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) *
      ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] s) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h, mul_smul, show c + e + f = c + f + e by ring]
  exact smul_left_mem M hr (smul_right_mem M hs hx)

end GradedKlrPairModule


section Regular

variable (G k) in
def klrRegular (ν : I →₀ ℕ) : Submodule (G.KlrHull k ν.degree) (G.KlrHull k ν.degree) :=
  Submodule.span _ {G.klrUnit k ν}

variable {ν : I →₀ ℕ}

theorem klrUnit_mem_klrGradedPart : G.klrUnit k ν ∈ G.klrGradedPart k ν.degree 0 := by
  rw [klrUnit_eq_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := gen_mem_klrGradedPart (G := G) (k := k) (Gen.idem j)
  rwa [klrDegree_idem] at h

theorem mul_klrUnit_of_mem_klrRegular {x : G.KlrHull k ν.degree} (hx : x ∈ G.klrRegular k ν) :
    x * G.klrUnit k ν = x := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_eq_mul, mul_assoc, klrUnit_mul_self]

variable (G k) in
def klrRegularPart (ν : I →₀ ℕ) (d : ℤ) : Submodule k (G.klrRegular k ν) :=
  (G.klrGradedPart k ν.degree d).comap ((G.klrRegular k ν).subtype.restrictScalars k)

theorem mem_klrRegularPart {d : ℤ} {x : G.klrRegular k ν} :
    x ∈ G.klrRegularPart k ν d ↔ (x : G.KlrHull k ν.degree) ∈ G.klrGradedPart k ν.degree d :=
  Iff.rfl

theorem mul_klrUnit_mem_klrRegular (y : G.KlrHull k ν.degree) :
    y * G.klrUnit k ν ∈ G.klrRegular k ν := by
  have h := Submodule.smul_mem (G.klrRegular k ν) y
    (Submodule.mem_span_singleton_self (G.klrUnit k ν))
  rwa [smul_eq_mul] at h

theorem klrRegularPart_iSupIndep : iSupIndep (G.klrRegularPart k ν) := by
  have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (G.isInternal_klrGradedPart k ν.degree)).1
  refine iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_
  have hle : (⨆ (e : ℤ) (_ : e ≠ d), G.klrRegularPart k ν e) ≤
      (⨆ (e : ℤ) (_ : e ≠ d), G.klrGradedPart k ν.degree e).comap
        ((G.klrRegular k ν).subtype.restrictScalars k) :=
    iSup₂_le fun e he => Submodule.comap_mono (le_iSup₂_of_le e he le_rfl)
  have hx1 : (x : G.KlrHull k ν.degree) ∈ G.klrGradedPart k ν.degree d := mem_klrRegularPart.1 hx
  have hx2 : (x : G.KlrHull k ν.degree) ∈ ⨆ (e : ℤ) (_ : e ≠ d), G.klrGradedPart k ν.degree e :=
    Submodule.mem_comap.1 (hle hx')
  exact (Submodule.coe_eq_zero (x := x)).1
    (Submodule.disjoint_def.1 (iSupIndep_def.1 hind d) _ hx1 hx2)

theorem klrRegularPart_iSup_eq_top : ⨆ d, G.klrRegularPart k ν d = ⊤ := by
  have hsup := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (G.isInternal_klrGradedPart k ν.degree)).2
  have hu : ∀ y : G.KlrHull k ν.degree, y * G.klrUnit k ν ∈ G.klrRegular k ν :=
    mul_klrUnit_mem_klrRegular
  have key : ∀ y : G.KlrHull k ν.degree,
      (⟨y * G.klrUnit k ν, hu y⟩ : G.klrRegular k ν) ∈ ⨆ d, G.klrRegularPart k ν d := by
    intro y
    have hy : y ∈ ⨆ d, G.klrGradedPart k ν.degree d := by rw [hsup]; trivial
    refine Submodule.iSup_induction (G.klrGradedPart k ν.degree)
      (motive := fun y => (⟨y * G.klrUnit k ν, hu y⟩ : G.klrRegular k ν) ∈
        ⨆ d, G.klrRegularPart k ν d) hy (fun d w hw => ?_) ?_ (fun w w' hw hw' => ?_)
    · refine Submodule.mem_iSup_of_mem d (mem_klrRegularPart.2 ?_)
      have h := SetLike.GradedMul.mul_mem hw (klrUnit_mem_klrGradedPart (G := G) (k := k) (ν := ν))
      rwa [add_zero] at h
    · have h0 : (⟨0 * G.klrUnit k ν, hu 0⟩ : G.klrRegular k ν) = 0 :=
        Subtype.ext (by rw [Submodule.coe_zero]; exact zero_mul _)
      rw [h0]
      exact zero_mem _
    · have hadd : (⟨(w + w') * G.klrUnit k ν, hu (w + w')⟩ : G.klrRegular k ν) =
          ⟨w * G.klrUnit k ν, hu w⟩ + ⟨w' * G.klrUnit k ν, hu w'⟩ :=
        Subtype.ext (by rw [Submodule.coe_add]; exact add_mul _ _ _)
      rw [hadd]
      exact add_mem hw hw'
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = ⟨(x : G.KlrHull k ν.degree) * G.klrUnit k ν, hu x⟩ :=
    Subtype.ext (mul_klrUnit_of_mem_klrRegular x.2).symm
  rw [hx]
  exact key x

variable (G k) in
def klrRegularModule (ν : I →₀ ℕ) : G.GradedKlrModule k ν where
  carrier := G.klrRegular k ν
  grading := G.klrRegularPart k ν
  isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (R := k) _).2
    ⟨klrRegularPart_iSupIndep, klrRegularPart_iSup_eq_top⟩
  gen_smul_mem g d x hx := by
    have h := SetLike.GradedMul.mul_mem (gen_mem_klrGradedPart (G := G) (k := k) g)
      (mem_klrRegularPart.1 hx)
    rw [add_comm] at h
    refine mem_klrRegularPart.2 ?_
    rw [Submodule.coe_smul, smul_eq_mul]
    exact h
  klrUnit_smul x := Subtype.ext (by
    rw [Submodule.coe_smul, smul_eq_mul]
    exact (klrUnit_commute G k ν (x : G.KlrHull k ν.degree)).eq.trans
      (mul_klrUnit_of_mem_klrRegular (G := G) (k := k) (ν := ν) x.2))

theorem klrRegularModule_finite (ν : I →₀ ℕ) :
    Module.Finite (G.KlrHull k ν.degree) (klrRegularModule G k ν).carrier :=
  Module.Finite.iff_fg.2 (Submodule.fg_span_singleton _)

variable (G k) in
abbrev klrRegularMod (ν : I →₀ ℕ) (a : ℤ) : G.KlrMod k ν :=
  ⟨(klrRegularModule G k ν).shift a, klrRegularModule_finite ν⟩

variable (G k) in
def klrRegularGen (ν : I →₀ ℕ) : G.klrRegular k ν :=
  ⟨G.klrUnit k ν, Submodule.mem_span_singleton_self _⟩

variable (G k) in
def regularIncl (ν : I →₀ ℕ) (a : ℤ) :
    ((klrRegularModule G k ν).shift a).carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree :=
  (G.klrRegular k ν).subtype

theorem smul_klrRegularGen (a : ℤ) (p : ((klrRegularModule G k ν).shift a).carrier) :
    regularIncl G k ν a p •
      (klrRegularGen G k ν : ((klrRegularModule G k ν).shift a).carrier) = p := by
  have h := (regularIncl G k ν a).map_smul (regularIncl G k ν a p)
    (klrRegularGen G k ν : ((klrRegularModule G k ν).shift a).carrier)
  rw [smul_eq_mul] at h
  have hp : (p : G.klrRegular k ν).1 * G.klrUnit k ν = (p : G.klrRegular k ν).1 :=
    mul_klrUnit_of_mem_klrRegular (p : G.klrRegular k ν).2
  exact Subtype.val_injective (h.trans hp)

theorem regularIncl_mem {a d : ℤ} {p : ((klrRegularModule G k ν).shift a).carrier}
    (hp : p ∈ ((klrRegularModule G k ν).shift a).grading d) :
    regularIncl G k ν a p ∈ G.klrGradedPart k ν.degree (d - a) :=
  hp

theorem klrRegularGen_mem (a : ℤ) :
    (klrRegularGen G k ν : ((klrRegularModule G k ν).shift a).carrier) ∈
      ((klrRegularModule G k ν).shift a).grading a := by
  show klrRegularGen G k ν ∈ G.klrRegularPart k ν (a - a)
  rw [sub_self]
  exact mem_klrRegularPart.2 klrUnit_mem_klrGradedPart

theorem projective_klrRegularMod (ν : I →₀ ℕ) (a : ℤ) : Projective (klrRegularMod G k ν a) := by
  refine ⟨fun {E X} f e _ => ?_⟩
  have he := KlrMod.surjective_of_epi e
  obtain ⟨x0, hx0, hx0y⟩ := GradedKlrModule.exists_mem_grading_of_surjective e.hom he
    (f.hom.map_mem a _ (klrRegularGen_mem (G := G) (k := k) (ν := ν) a))
  let gl : ((klrRegularModule G k ν).shift a).carrier →ₗ[G.KlrHull k ν.degree] E.obj.carrier :=
    (LinearMap.toSpanSingleton _ _ x0).comp (regularIncl G k ν a)
  refine ⟨ObjectProperty.homMk ⟨gl, fun d p hpd => ?_⟩, ?_⟩
  · have h := GradedKlrModule.smul_mem_of_mem_klrGradedPart E.obj (regularIncl_mem hpd) hx0
    rwa [show a + (d - a) = d by ring] at h
  · refine ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun p => ?_))
    show e.hom.hom (regularIncl G k ν a p • x0) = f.hom.hom p
    rw [LinearMap.map_smul, hx0y]
    exact (f.hom.hom.map_smul _ _).symm.trans (congrArg f.hom.hom (smul_klrRegularGen a p))

end Regular


namespace GradedKlrModule

variable {ν ν' : I →₀ ℕ}

def regularBoxLin (E : G.GradedKlrPairModule k ν ν') (a b : ℤ) (x : E.carrier) :
    ((klrRegularModule G k ν).shift a).carrier ⊗[k] ((klrRegularModule G k ν').shift b).carrier
      →ₗ[k] E.carrier :=
  ((LinearMap.toSpanSingleton (G.KlrPairHull k ν ν') E.carrier x).restrictScalars k) ∘ₗ
    TensorProduct.map ((regularIncl G k ν a).restrictScalars k)
      ((regularIncl G k ν' b).restrictScalars k)

theorem regularBoxLin_tmul (E : G.GradedKlrPairModule k ν ν') (a b : ℤ) (x : E.carrier)
    (p : ((klrRegularModule G k ν).shift a).carrier)
    (q : ((klrRegularModule G k ν').shift b).carrier) :
    regularBoxLin E a b x (p ⊗ₜ[k] q) =
      (regularIncl G k ν a p ⊗ₜ[k] regularIncl G k ν' b q) • x := by
  rw [regularBoxLin, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]

theorem regularBoxLin_boxAct (E : G.GradedKlrPairModule k ν ν') (a b : ℤ) (x : E.carrier)
    (z : G.KlrPairHull k ν ν')
    (t : ((klrRegularModule G k ν).shift a).carrier ⊗[k]
      ((klrRegularModule G k ν').shift b).carrier) :
    regularBoxLin E a b x (boxAct ((klrRegularModule G k ν).shift a)
      ((klrRegularModule G k ν').shift b) z t) = z • regularBoxLin E a b x t := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero]
    exact (zero_smul (G.KlrPairHull k ν ν') (regularBoxLin E a b x t)).symm
  | tmul r s =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | tmul p q =>
      rw [boxAct_tmul_tmul, regularBoxLin_tmul, regularBoxLin_tmul, LinearMap.map_smul,
        LinearMap.map_smul, smul_eq_mul, smul_eq_mul, ← Algebra.TensorProduct.tmul_mul_tmul,
        mul_smul]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, smul_add]
  | add z z' hz hz' => rw [map_add, LinearMap.add_apply, map_add, hz, hz', add_smul]

theorem projective_boxProd_klrRegularMod (ν ν' : I →₀ ℕ) (a b : ℤ) :
    Projective (boxProdMod (klrRegularMod G k ν a) (klrRegularMod G k ν' b)) := by
  refine ⟨fun {E X} f e _ => ?_⟩
  have he := KlrPairMod.surjective_of_epi e
  let R := (klrRegularModule G k ν).shift a
  let R' := (klrRegularModule G k ν').shift b
  let g : R.carrier := klrRegularGen G k ν
  let g' : R'.carrier := klrRegularGen G k ν'
  have hw : (g ⊗ₜ[k] g' : (R.boxProd R').carrier) ∈ (R.boxProd R').grading (a + b) :=
    tmul_mem_boxProd_grading R R' (klrRegularGen_mem a) (klrRegularGen_mem b)
  obtain ⟨x0, hx0, hx0y⟩ := GradedKlrPairModule.exists_mem_grading_of_surjective e.hom he
    (f.hom.map_mem (a + b) _ hw)
  let φ : (R.boxProd R').carrier →ₗ[G.KlrPairHull k ν ν'] E.obj.carrier :=
    { toFun := regularBoxLin E.obj a b x0
      map_add' := map_add _
      map_smul' := fun z t => regularBoxLin_boxAct E.obj a b x0 z t }
  have hφ : ∀ (d : ℤ) (t : (R.boxProd R').carrier), t ∈ (R.boxProd R').grading d →
      φ t ∈ E.obj.grading d := by
    intro d t ht
    have key : boxGrading R R' d ≤ (E.obj.grading d).comap (regularBoxLin E.obj a b x0) := by
      refine iSup_le fun p => iSup_le fun hp => ?_
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul m n =>
        show regularBoxLin E.obj a b x0 ((m : R.carrier) ⊗ₜ[k] (n : R'.carrier)) ∈
          E.obj.grading d
        rw [regularBoxLin_tmul]
        have h := GradedKlrPairModule.smul_tmul_mem E.obj (regularIncl_mem m.2)
          (regularIncl_mem n.2) hx0
        rwa [show a + b + (p.1 - a) + (p.2 - b) = d by rw [← hp]; ring] at h
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    exact key ht
  refine ⟨ObjectProperty.homMk ⟨φ, hφ⟩, ?_⟩
  refine ObjectProperty.hom_ext _ (GradedKlrPairModule.Hom.ext (LinearMap.ext fun t => ?_))
  show e.hom.hom (regularBoxLin E.obj a b x0 t) = f.hom.hom t
  let w : (R.boxProd R').carrier := g ⊗ₜ[k] g'
  have hx0w : e.hom.hom x0 = f.hom.hom w := hx0y
  have key : ∀ t : (R.boxProd R').carrier, e.hom.hom (regularBoxLin E.obj a b x0 t) =
      f.hom.hom t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      exact (congrArg e.hom.hom (map_zero (regularBoxLin E.obj a b x0))).trans
        ((map_zero e.hom.hom).trans (map_zero f.hom.hom).symm)
    | tmul p q =>
      have h4 : ((regularIncl G k ν a p ⊗ₜ[k] regularIncl G k ν' b q : G.KlrPairHull k ν ν') • w :
          (R.boxProd R').carrier) = p ⊗ₜ[k] q := by
        show boxAct R R' _ (g ⊗ₜ[k] g') = _
        rw [boxAct_tmul_tmul]
        exact congrArg₂ (fun (x : R.carrier) (y : R'.carrier) => x ⊗ₜ[k] y)
          (smul_klrRegularGen a p) (smul_klrRegularGen b q)
      rw [regularBoxLin_tmul, LinearMap.map_smul, hx0w]
      exact (f.hom.hom.map_smul _ w).symm.trans (congrArg f.hom.hom h4)
    | add t t' ht ht' =>
      have h1 : regularBoxLin E.obj a b x0 (t + t') =
          regularBoxLin E.obj a b x0 t + regularBoxLin E.obj a b x0 t' := map_add _ t t'
      rw [h1, map_add, ht, ht']
      exact (map_add f.hom.hom t t').symm
  exact key t

end GradedKlrModule


section Free

variable {ν : I →₀ ℕ}

variable (G k) in
abbrev klrFreeModule (ν : I →₀ ℕ) {n : ℕ} (a : Fin n → ℤ) : G.GradedKlrModule k ν :=
  GradedKlrModule.directSum fun l : Fin n => (klrRegularModule G k ν).shift (a l)

variable (G k) in
abbrev klrFreeMod (ν : I →₀ ℕ) {n : ℕ} (a : Fin n → ℤ) : G.KlrMod k ν :=
  ⟨klrFreeModule G k ν a,
    GradedKlrModule.directSum_finite _ fun _ => klrRegularModule_finite (G := G) (k := k) ν⟩

def freeLin {n : ℕ} (a : Fin n → ℤ) (M : G.GradedKlrModule k ν) (m : Fin n → M.carrier) :
    (DirectSum (Fin n) fun l => ((klrRegularModule G k ν).shift (a l)).carrier)
      →ₗ[G.KlrHull k ν.degree] M.carrier :=
  DirectSum.toModule (G.KlrHull k ν.degree) (Fin n) M.carrier fun l =>
    (LinearMap.toSpanSingleton _ _ (m l)).comp (regularIncl G k ν (a l))

theorem freeLin_of {n : ℕ} (a : Fin n → ℤ) (M : G.GradedKlrModule k ν) (m : Fin n → M.carrier)
    (l : Fin n) (p : ((klrRegularModule G k ν).shift (a l)).carrier) :
    freeLin a M m (DirectSum.of (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l p) =
      regularIncl G k ν (a l) p • m l := by
  unfold freeLin
  exact DirectSum.toModule_lof (G.KlrHull k ν.degree)
    (M := fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l p

def freeLift {n : ℕ} {a : Fin n → ℤ} (M : G.GradedKlrModule k ν) (m : Fin n → M.carrier)
    (hm : ∀ l, m l ∈ M.grading (a l)) : klrFreeModule G k ν a ⟶ M where
  hom := freeLin a M m
  map_mem d x hx := by
    classical
    let y : DirectSum (Fin n) fun l => ((klrRegularModule G k ν).shift (a l)).carrier := x
    have hy : ∀ l, y l ∈ ((klrRegularModule G k ν).shift (a l)).grading d := hx
    show freeLin a M m y ∈ M.grading d
    rw [← DirectSum.sum_support_of y, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [freeLin_of]
    have h := GradedKlrModule.smul_mem_of_mem_klrGradedPart M (regularIncl_mem (hy l)) (hm l)
    rwa [show a l + (d - a l) = d by ring] at h

theorem freeLift_of {n : ℕ} {a : Fin n → ℤ} (M : G.GradedKlrModule k ν) (m : Fin n → M.carrier)
    (hm : ∀ l, m l ∈ M.grading (a l)) (l : Fin n) :
    (freeLift M m hm).hom (DirectSum.of (fun l : Fin n =>
      ((klrRegularModule G k ν).shift (a l)).carrier) l (klrRegularGen G k ν)) = m l :=
  (freeLin_of a M m l (klrRegularGen G k ν)).trans (M.klrUnit_smul (m l))

theorem exists_freeCover (M : G.KlrMod k ν) :
    ∃ (n : ℕ) (a : Fin n → ℤ) (π : klrFreeMod G k ν a ⟶ M), Function.Surjective π.hom.hom := by
  classical
  have hM := M.property
  obtain ⟨S, hS⟩ := hM.fg_top
  let _ := M.obj.isInternal.chooseDecomposition
  let T : Finset (ℤ × M.obj.carrier) := S.biUnion fun s =>
    (DirectSum.decompose M.obj.grading s).support.image fun d =>
      (d, ((DirectSum.decompose M.obj.grading s d : M.obj.grading d) : M.obj.carrier))
  have hT : ∀ p ∈ T, p.2 ∈ M.obj.grading p.1 := by
    intro p hp
    obtain ⟨s, -, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hp
    exact (DirectSum.decompose M.obj.grading s d).2
  let e := T.equivFin
  let a : Fin T.card → ℤ := fun l => (e.symm l).1.1
  let m : Fin T.card → M.obj.carrier := fun l => (e.symm l).1.2
  have hm : ∀ l, m l ∈ M.obj.grading (a l) := fun l => hT _ (e.symm l).2
  let π : klrFreeMod G k ν a ⟶ M := ObjectProperty.homMk (freeLift M.obj m hm)
  refine ⟨T.card, a, π, ?_⟩
  have hmem : ∀ p ∈ T, p.2 ∈ LinearMap.range π.hom.hom := by
    intro p hp
    refine ⟨DirectSum.of (fun l : Fin T.card =>
      ((klrRegularModule G k ν).shift (a l)).carrier) (e ⟨p, hp⟩) (klrRegularGen G k ν), ?_⟩
    have h := freeLift_of M.obj m hm (e ⟨p, hp⟩)
    have he : (e.symm (e ⟨p, hp⟩)).1 = p := by rw [Equiv.symm_apply_apply]
    exact h.trans (congrArg Prod.snd he)
  have hS' : ∀ s ∈ S, s ∈ LinearMap.range π.hom.hom := by
    intro s hs
    rw [← DirectSum.sum_support_decompose M.obj.grading s]
    refine Submodule.sum_mem _ fun d hd => ?_
    refine hmem (d, _) (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2 ⟨d, hd, rfl⟩⟩)
  have htop : LinearMap.range π.hom.hom = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact Submodule.span_le.2 hS'
  exact LinearMap.range_eq_top.1 htop

end Free


namespace GradedKlrModule

variable {ν ν' : I →₀ ℕ} {n n' : ℕ} (a : Fin n → ℤ) (b : Fin n' → ℤ)

def freeBoxLin (E : G.GradedKlrPairModule k ν ν') (x : Fin n → Fin n' → E.carrier) :
    (DirectSum (Fin n) fun l => ((klrRegularModule G k ν).shift (a l)).carrier) ⊗[k]
      (DirectSum (Fin n') fun j => ((klrRegularModule G k ν').shift (b j)).carrier)
      →ₗ[k] E.carrier :=
  ∑ l, ∑ j, regularBoxLin E (a l) (b j) (x l j) ∘ₗ TensorProduct.map
    ((DirectSum.component (G.KlrHull k ν.degree) (Fin n)
      (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l).restrictScalars k)
    ((DirectSum.component (G.KlrHull k ν'.degree) (Fin n')
      (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j).restrictScalars k)

theorem freeBoxLin_of (E : G.GradedKlrPairModule k ν ν') (x : Fin n → Fin n' → E.carrier)
    (l : Fin n) (j : Fin n') (p : ((klrRegularModule G k ν).shift (a l)).carrier)
    (q : ((klrRegularModule G k ν').shift (b j)).carrier) :
    freeBoxLin a b E x
        (DirectSum.lof (G.KlrHull k ν.degree) (Fin n)
          (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l p ⊗ₜ[k]
        DirectSum.lof (G.KlrHull k ν'.degree) (Fin n')
          (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j q) =
      regularBoxLin E (a l) (b j) (x l j) (p ⊗ₜ[k] q) := by
  unfold freeBoxLin
  rw [LinearMap.sum_apply, Finset.sum_eq_single l, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, DirectSum.component.lof_self,
      DirectSum.component.lof_self]
  · intro j' _ hj'
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, DirectSum.component.lof_self, DirectSum.component.of,
      dif_neg (Ne.symm hj'), tmul_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h
  · intro l' _ hl'
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, DirectSum.component.of, dif_neg (Ne.symm hl'),
      zero_tmul, map_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem freeBoxLin_tmul (E : G.GradedKlrPairModule k ν ν') (x : Fin n → Fin n' → E.carrier)
    (u : DirectSum (Fin n) fun l => ((klrRegularModule G k ν).shift (a l)).carrier)
    (v : DirectSum (Fin n') fun j => ((klrRegularModule G k ν').shift (b j)).carrier) :
    freeBoxLin a b E x (u ⊗ₜ[k] v) = ∑ l, ∑ j, regularBoxLin E (a l) (b j) (x l j)
      (DirectSum.component (G.KlrHull k ν.degree) (Fin n)
          (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l u ⊗ₜ[k]
        DirectSum.component (G.KlrHull k ν'.degree) (Fin n')
          (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j v) := by
  unfold freeBoxLin
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.sum_apply]
  rfl

theorem freeBoxLin_boxAct (E : G.GradedKlrPairModule k ν ν') (x : Fin n → Fin n' → E.carrier)
    (z : G.KlrPairHull k ν ν')
    (t : (DirectSum (Fin n) fun l => ((klrRegularModule G k ν).shift (a l)).carrier) ⊗[k]
      (DirectSum (Fin n') fun j => ((klrRegularModule G k ν').shift (b j)).carrier)) :
    freeBoxLin a b E x (boxAct (klrFreeModule G k ν a) (klrFreeModule G k ν' b) z t) =
      z • freeBoxLin a b E x t := by
  let F := klrFreeModule G k ν a
  let F' := klrFreeModule G k ν' b
  let φ := freeBoxLin a b E x
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg φ ((congrArg (fun g : Module.End k (F.carrier ⊗[k] F'.carrier) => g t)
      (map_zero (boxAct F F'))).trans (LinearMap.zero_apply _))).trans (map_zero φ)).trans
      (zero_smul (G.KlrPairHull k ν ν') (φ t)).symm
  | tmul r s =>
    induction t using TensorProduct.induction_on with
    | zero =>
      exact ((congrArg φ (map_zero (boxAct F F' (r ⊗ₜ[k] s)))).trans (map_zero φ)).trans
        ((congrArg (fun y => (r ⊗ₜ[k] s) • y) (map_zero φ)).trans (smul_zero _)).symm
    | tmul u v =>
      have key : ∀ l j, regularBoxLin E (a l) (b j) (x l j)
          (DirectSum.component (G.KlrHull k ν.degree) (Fin n)
              (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l (r • u) ⊗ₜ[k]
            DirectSum.component (G.KlrHull k ν'.degree) (Fin n')
              (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j (s • v)) =
          (r ⊗ₜ[k] s) • regularBoxLin E (a l) (b j) (x l j)
            (DirectSum.component (G.KlrHull k ν.degree) (Fin n)
                (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l u ⊗ₜ[k]
              DirectSum.component (G.KlrHull k ν'.degree) (Fin n')
                (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j v) := by
        intro l j
        rw [LinearMap.map_smul, LinearMap.map_smul, ← boxAct_tmul_tmul, regularBoxLin_boxAct]
      calc φ (boxAct F F' (r ⊗ₜ[k] s) (u ⊗ₜ[k] v))
          = φ ((r • u) ⊗ₜ[k] (s • v)) := congrArg φ (boxAct_tmul_tmul F F' r s u v)
        _ = _ := freeBoxLin_tmul a b E x (r • u) (s • v)
        _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => key l j
        _ = (r ⊗ₜ[k] s) • φ (u ⊗ₜ[k] v) := by
          rw [freeBoxLin_tmul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun l _ => (Finset.smul_sum ..).symm
    | add t t' ht ht' =>
      exact ((congrArg φ (map_add (boxAct F F' (r ⊗ₜ[k] s)) t t')).trans
        ((map_add φ _ _).trans (congrArg₂ (· + ·) ht ht'))).trans
        ((congrArg (fun y => (r ⊗ₜ[k] s) • y) (map_add φ t t')).trans (smul_add _ _ _)).symm
  | add z z' hz hz' =>
    exact ((congrArg φ ((congrArg (fun g : Module.End k (F.carrier ⊗[k] F'.carrier) => g t)
      (map_add (boxAct F F') z z')).trans (LinearMap.add_apply _ _ _))).trans
      ((map_add φ _ _).trans (congrArg₂ (· + ·) hz hz'))).trans (add_smul _ _ _).symm

theorem projective_boxProd_klrFreeMod (ν ν' : I →₀ ℕ) {n n' : ℕ} (a : Fin n → ℤ)
    (b : Fin n' → ℤ) : Projective (boxProdMod (klrFreeMod G k ν a) (klrFreeMod G k ν' b)) := by
  classical
  refine ⟨fun {E X} f e _ => ?_⟩
  have he := KlrPairMod.surjective_of_epi e
  let F := klrFreeModule G k ν a
  let F' := klrFreeModule G k ν' b
  let u : Fin n → F.carrier := fun l => DirectSum.lof (G.KlrHull k ν.degree) (Fin n)
    (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l (klrRegularGen G k ν)
  let u' : Fin n' → F'.carrier := fun j => DirectSum.lof (G.KlrHull k ν'.degree) (Fin n')
    (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j (klrRegularGen G k ν')
  have hu : ∀ l, u l ∈ F.grading (a l) := fun l =>
    GradedKlrModule.of_mem_directSumGrading (fun l => (klrRegularModule G k ν).shift (a l))
      (klrRegularGen_mem (a l))
  have hu' : ∀ j, u' j ∈ F'.grading (b j) := fun j =>
    GradedKlrModule.of_mem_directSumGrading (fun j => (klrRegularModule G k ν').shift (b j))
      (klrRegularGen_mem (b j))
  have hw : ∀ l j, (u l ⊗ₜ[k] u' j : (F.boxProd F').carrier) ∈ (F.boxProd F').grading (a l + b j) :=
    fun l j => tmul_mem_boxProd_grading F F' (hu l) (hu' j)
  choose x hx hxy using fun l j =>
    GradedKlrPairModule.exists_mem_grading_of_surjective e.hom he (f.hom.map_mem _ _ (hw l j))
  let φ : (F.boxProd F').carrier →ₗ[G.KlrPairHull k ν ν'] E.obj.carrier :=
    { toFun := freeBoxLin a b E.obj x
      map_add' := map_add _
      map_smul' := fun z t => freeBoxLin_boxAct a b E.obj x z t }
  have hφ : ∀ (d : ℤ) (t : (F.boxProd F').carrier), t ∈ (F.boxProd F').grading d →
      φ t ∈ E.obj.grading d := by
    intro d t ht
    have key : boxGrading F F' d ≤ (E.obj.grading d).comap (freeBoxLin a b E.obj x) := by
      refine iSup_le fun p => iSup_le fun hp => ?_
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul m m' =>
        show freeBoxLin a b E.obj x ((m : F.carrier) ⊗ₜ[k] (m' : F'.carrier)) ∈ E.obj.grading d
        rw [show freeBoxLin a b E.obj x ((m : F.carrier) ⊗ₜ[k] (m' : F'.carrier)) = _ from
          freeBoxLin_tmul a b E.obj x (m : F.carrier) (m' : F'.carrier)]
        refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun j _ => ?_
        rw [regularBoxLin_tmul]
        have hm : DirectSum.component (G.KlrHull k ν.degree) (Fin n)
            (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l (m : F.carrier) ∈
            ((klrRegularModule G k ν).shift (a l)).grading p.1 := m.2 l
        have hm' : DirectSum.component (G.KlrHull k ν'.degree) (Fin n')
            (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j (m' : F'.carrier) ∈
            ((klrRegularModule G k ν').shift (b j)).grading p.2 := m'.2 j
        have h := GradedKlrPairModule.smul_tmul_mem E.obj (regularIncl_mem hm)
          (regularIncl_mem hm') (hx l j)
        rwa [show a l + b j + (p.1 - a l) + (p.2 - b j) = d by rw [← hp]; ring] at h
      | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
    exact key ht
  have gen_case : ∀ (l : Fin n) (j : Fin n') (p : ((klrRegularModule G k ν).shift (a l)).carrier)
      (q : ((klrRegularModule G k ν').shift (b j)).carrier),
      e.hom.hom (freeBoxLin a b E.obj x
        (DirectSum.lof (G.KlrHull k ν.degree) (Fin n)
          (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l p ⊗ₜ[k]
        DirectSum.lof (G.KlrHull k ν'.degree) (Fin n')
          (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j q)) =
      f.hom.hom (DirectSum.lof (G.KlrHull k ν.degree) (Fin n)
          (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l p ⊗ₜ[k]
        DirectSum.lof (G.KlrHull k ν'.degree) (Fin n')
          (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j q) := by
    intro l j p q
    rw [freeBoxLin_of, regularBoxLin_tmul, LinearMap.map_smul, hxy l j]
    refine (f.hom.hom.map_smul _ _).symm.trans (congrArg f.hom.hom ?_)
    show boxAct F F' _ (u l ⊗ₜ[k] u' j) = _
    rw [boxAct_tmul_tmul]
    exact congrArg₂ (fun (y : F.carrier) (y' : F'.carrier) => y ⊗ₜ[k] y')
      (((DirectSum.lof (G.KlrHull k ν.degree) (Fin n)
          (fun l => ((klrRegularModule G k ν).shift (a l)).carrier) l).map_smul
          (regularIncl G k ν (a l) p) (klrRegularGen G k ν)).symm.trans
        (congrArg _ (smul_klrRegularGen (a l) p)))
      (((DirectSum.lof (G.KlrHull k ν'.degree) (Fin n')
          (fun j => ((klrRegularModule G k ν').shift (b j)).carrier) j).map_smul
          (regularIncl G k ν' (b j) q) (klrRegularGen G k ν')).symm.trans
        (congrArg _ (smul_klrRegularGen (b j) q)))
  have key2 : ∀ t : (DirectSum (Fin n) fun l => ((klrRegularModule G k ν).shift (a l)).carrier)
      ⊗[k] (DirectSum (Fin n') fun j => ((klrRegularModule G k ν').shift (b j)).carrier),
      e.hom.hom (freeBoxLin a b E.obj x t) = f.hom.hom t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      exact (congrArg e.hom.hom (map_zero _)).trans ((map_zero _).trans (map_zero f.hom.hom).symm)
    | tmul v v' =>
      induction v using DirectSum.induction_on with
      | zero =>
        rw [zero_tmul]
        exact (congrArg e.hom.hom (map_zero _)).trans
          ((map_zero _).trans (map_zero f.hom.hom).symm)
      | add v₁ v₂ h₁ h₂ =>
        rw [add_tmul]
        exact (congrArg e.hom.hom (map_add _ _ _)).trans ((map_add _ _ _).trans
          ((congrArg₂ (· + ·) h₁ h₂).trans (map_add f.hom.hom _ _).symm))
      | of l p =>
        induction v' using DirectSum.induction_on with
        | zero =>
          rw [tmul_zero]
          exact (congrArg e.hom.hom (map_zero _)).trans
            ((map_zero _).trans (map_zero f.hom.hom).symm)
        | add v₁ v₂ h₁ h₂ =>
          rw [tmul_add]
          exact (congrArg e.hom.hom (map_add _ _ _)).trans ((map_add _ _ _).trans
            ((congrArg₂ (· + ·) h₁ h₂).trans (map_add f.hom.hom _ _).symm))
        | of j q => exact gen_case l j p q
    | add t t' ht ht' =>
      exact (congrArg e.hom.hom (map_add _ _ _)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) ht ht').trans (map_add f.hom.hom _ _).symm))
  exact ⟨ObjectProperty.homMk ⟨φ, hφ⟩, ObjectProperty.hom_ext _
    (GradedKlrPairModule.Hom.ext (LinearMap.ext fun t => key2 t))⟩

end GradedKlrModule

end SimpleGraph


universe uI uk

namespace SimpleGraph

variable {I : Type uI} {G : SimpleGraph I} {k : Type uk} [CommRing k] {ν ν' : I →₀ ℕ}

namespace GradedKlrModule

theorem boxProd_projective (P : G.KlrPMod.{max uI uk} k ν) (Q : G.KlrPMod.{max uI uk} k ν') :
    Projective (boxProdMod P.obj Q.obj) := by
  obtain ⟨n, a, π, hπ⟩ := exists_freeCover P.obj
  obtain ⟨n', b, π', hπ'⟩ := exists_freeCover Q.obj
  have := projective_boxProd_klrFreeMod (G := G) (k := k) ν ν' a b
  exact boxProd_projective_of_cover P Q π π' hπ hπ'

def boxProdPMod (P : G.KlrPMod.{max uI uk} k ν) (Q : G.KlrPMod.{max uI uk} k ν') :
    G.KlrPairPMod.{max uI uk} k ν ν' :=
  ⟨boxProdMod P.obj Q.obj, boxProd_projective P Q⟩

end GradedKlrModule

end SimpleGraph

