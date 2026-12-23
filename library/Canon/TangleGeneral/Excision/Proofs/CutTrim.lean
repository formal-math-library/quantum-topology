import Canon.TangleGeneral.Excision.Proofs.CutModel
import Canon.TangleGeneral.Local.Proofs.Trimming

/-!
# Trimmings of cut models

A scale shrinks every interval of a member of a cut model about its centre; both ends stay
monotone in the interval.  The member cut to the box of the shrunk intervals, with these as its
intervals, is the trimmed member.  Families stay families, since the shrunk intervals lie inside
the intervals, and the laws of cutting give a trimming of the diagram of families.

## Main definitions

* `TangleGeneral.Excision.trimLo`, `trimHi`: the shrunk ends.
* `TangleGeneral.Excision.CutModel.trimMember`: the trimmed member.
* `TangleGeneral.Excision.CutModel.trimming`: the trimming of the diagram of families.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open CobordismLow.Tower (Scale)

noncomputable section

namespace TangleGeneral.Excision

variable {n N : ℕ} {K : Fin N → ℕ}

/-- The left ends shrunk about the centres by a factor. -/
def trimLo (r : ℝ) (lo hi : ∀ i, Fin (K i + 1) → ℝ) (i : Fin N) (j : Fin (K i + 1)) : ℝ :=
  (1 + r) / 2 * lo i j + (1 - r) / 2 * hi i j

/-- The right ends shrunk about the centres by a factor. -/
def trimHi (r : ℝ) (lo hi : ∀ i, Fin (K i + 1) → ℝ) (i : Fin N) (j : Fin (K i + 1)) : ℝ :=
  (1 - r) / 2 * lo i j + (1 + r) / 2 * hi i j

variable {r : ℝ} {lo hi : ∀ i, Fin (K i + 1) → ℝ} {i : Fin N} {j : Fin (K i + 1)}

/-- A shrunk left end is not left of the end. -/
theorem le_trimLo (hr : r ≤ 1) (h : lo i j ≤ hi i j) : lo i j ≤ trimLo r lo hi i j := by
  unfold trimLo
  nlinarith

/-- A shrunk right end is not right of the end. -/
theorem trimHi_le (hr : r ≤ 1) (h : lo i j ≤ hi i j) : trimHi r lo hi i j ≤ hi i j := by
  unfold trimHi
  nlinarith

/-- A shrunk interval is not empty. -/
theorem trimLo_lt_trimHi (hr : 0 < r) (h : lo i j < hi i j) :
    trimLo r lo hi i j < trimHi r lo hi i j := by
  unfold trimLo trimHi
  nlinarith

/-- Shrunk left ends stay monotone. -/
theorem monotone_trimLo (hr : r ∈ Ioc (0 : ℝ) 1) (hlo : Monotone (lo i)) (hhi : Monotone (hi i)) :
    Monotone (trimLo r lo hi i) := fun a b hab ↦ add_le_add
  (mul_le_mul_of_nonneg_left (hlo hab) (by linarith [hr.1]))
  (mul_le_mul_of_nonneg_left (hhi hab) (by linarith [hr.2]))

/-- Shrunk right ends stay monotone. -/
theorem monotone_trimHi (hr : r ∈ Ioc (0 : ℝ) 1) (hlo : Monotone (lo i)) (hhi : Monotone (hi i)) :
    Monotone (trimHi r lo hi i) := fun a b hab ↦ add_le_add
  (mul_le_mul_of_nonneg_left (hlo hab) (by linarith [hr.2]))
  (mul_le_mul_of_nonneg_left (hhi hab) (by linarith [hr.1]))

/-- Shrinking twice shrinks the left ends by the product. -/
theorem trimLo_trimLo (r r' : ℝ) (lo hi : ∀ i, Fin (K i + 1) → ℝ) :
    trimLo r' (trimLo r lo hi) (trimHi r lo hi) = trimLo (r * r') lo hi := by
  funext i j
  unfold trimLo trimHi
  ring

/-- Shrinking twice shrinks the right ends by the product. -/
theorem trimHi_trimHi (r r' : ℝ) (lo hi : ∀ i, Fin (K i + 1) → ℝ) :
    trimHi r' (trimLo r lo hi) (trimHi r lo hi) = trimHi (r * r') lo hi := by
  funext i j
  unfold trimLo trimHi
  ring

namespace CutModel

variable (M : CutModel n N)

/-- A member cut to its intervals shrunk by a factor. -/
abbrev trimMember (r : ℝ) (μ : M.Member K) : M.Member K :=
  M.regrid (trimLo r (M.base μ).lo (M.base μ).hi) (trimHi r (M.base μ).lo (M.base μ).hi) μ

variable {M} {l : ℕ}

/-- Trimming by a continuous factor keeps families. -/
theorem isFamily_trimMember {P : Type} [TopologicalSpace P] {v : P → M.Member K}
    (hv : M.IsFamily v) (r : C(P, ℝ)) (hr : ∀ s, r s ∈ Ioc (0 : ℝ) 1) :
    M.IsFamily fun s ↦ M.trimMember (r s) (v s) := by
  obtain ⟨F, hF⟩ := M.isMemberFamily hv
  refine M.isFamily_regrid hv ?_
  simp only [← congrFun hF]
  let J : ParamGrid K P :=
    { lo := fun i j ↦ ⟨fun s ↦ trimLo (r s) (F.member s).lo (F.member s).hi i j, by
        simp only [trimLo, ParamFamily.member]; fun_prop⟩
      hi := fun i j ↦ ⟨fun s ↦ trimHi (r s) (F.member s).lo (F.member s).hi i j, by
        simp only [trimHi, ParamFamily.member]; fun_prop⟩
      lo_lt_hi := fun i j s ↦ trimLo_lt_trimHi (hr s).1 (F.grid.lo_lt_hi i j s)
      monotone_lo := fun i s ↦ monotone_trimLo (lo := (F.member s).lo) (hi := (F.member s).hi)
        (hr s) (F.grid.monotone_lo i s) (F.grid.monotone_hi i s)
      monotone_hi := fun i s ↦ monotone_trimHi (lo := (F.member s).lo) (hi := (F.member s).hi)
        (hr s) (F.grid.monotone_lo i s) (F.grid.monotone_hi i s) }
  refine isMemberFamily_regridMember ⟨F, rfl⟩ J (fun i s ↦
    ⟨le_trimLo (hr s).2 (F.grid.lo_lt_hi i 0 s).le,
      trimHi_le (hr s).2 (F.grid.lo_lt_hi i _ s).le⟩) fun s β e he _ i j hj ↦ ?_
  obtain ⟨d, hd⟩ := F.isFamily β
  exact hd.submersive (e, s) he i j
    ⟨(le_trimLo (hr s).2 (F.grid.lo_lt_hi i j s).le).trans hj.1,
      hj.2.trans (trimHi_le (hr s).2 (F.grid.lo_lt_hi i j s).le)⟩

/-- A family trimmed by a scale. -/
def trimFamily (r : Scale l) (v : (M.level K) _⦋l⦌) : (M.level K) _⦋l⦌ :=
  ⟨fun s ↦ M.trimMember (r.1 s) (v.1 s), isFamily_trimMember v.2 r.1 r.2⟩

/-- Trimming twice is trimming by the product. -/
theorem trimFamily_trimFamily (r r' : Scale l) (v : (M.level K) _⦋l⦌) :
    trimFamily r' (trimFamily r v) = trimFamily (r.mul r') v := by
  refine Subtype.ext (funext fun s ↦ ?_)
  change M.trimMember (r'.1 s) (M.trimMember (r.1 s) (v.1 s)) =
    M.trimMember (r.1 s * r'.1 s) (v.1 s)
  have hlt : ∀ i j, trimLo (r.1 s) (M.base (v.1 s)).lo (M.base (v.1 s)).hi i j ≤
      trimHi (r.1 s) (M.base (v.1 s)).lo (M.base (v.1 s)).hi i j := fun i j ↦
    (trimLo_lt_trimHi (r.2 s).1 ((intervals v i).lo_lt_hi j s)).le
  unfold trimMember
  rw [M.base_regrid]
  simp only [regridMember]
  rw [M.regrid_regrid, trimLo_trimLo, trimHi_trimHi]
  exact fun i ↦ ⟨le_trimLo (r'.2 s).2 (hlt i 0), trimHi_le (r'.2 s).2 (hlt i _)⟩

/-- The scale one changes no family. -/
theorem trimFamily_one (v : (M.level K) _⦋l⦌) : trimFamily (Scale.one l) v = v := by
  refine Subtype.ext (funext fun s ↦ Eq.trans ?_ (M.regrid_self v.2 s))
  change M.trimMember 1 (v.1 s) = _
  unfold trimMember
  congr 1 <;> funext i j <;> simp [trimLo, trimHi]

/-- Trimming commutes with the maps of the diagram. -/
theorem map_trimFamily {d d' : (Fin N → SimplexCategory)ᵒᵖ} (g : d ⟶ d') (r : Scale l)
    (v : (M.diagram.obj d) _⦋l⦌) :
    (M.diagram.map g).app (op ⦋l⦌) (trimFamily r v) =
      trimFamily r ((M.diagram.map g).app (op ⦋l⦌) v) := by
  refine Subtype.ext (funext fun s ↦ ?_)
  let a : ∀ i, Fin ((d'.unop i).len + 1) →o Fin ((d.unop i).len + 1) :=
    fun i ↦ (g.unop i).toOrderHom
  change M.select a (M.trimMember (r.1 s) (v.1 s)) = M.trimMember (r.1 s) (M.select a (v.1 s))
  unfold select trimMember
  rw [M.base_regrid, M.base_regrid]
  simp only [regridMember]
  rw [M.regrid_regrid, M.regrid_regrid]
  · rfl
  · exact fun i ↦
      ⟨le_trimLo (lo := fun i j ↦ (M.base (v.1 s)).lo i (a i j))
          (hi := fun i j ↦ (M.base (v.1 s)).hi i (a i j)) (r.2 s).2
          ((intervals v i).lo_lt_hi (a i 0) s).le,
        trimHi_le (lo := fun i j ↦ (M.base (v.1 s)).lo i (a i j))
          (hi := fun i j ↦ (M.base (v.1 s)).hi i (a i j)) (r.2 s).2
          ((intervals v i).lo_lt_hi (a i (Fin.last _)) s).le⟩
  · exact fun i ↦
      ⟨monotone_trimLo (r.2 s) ((intervals v i).monotone_lo s) ((intervals v i).monotone_hi s)
          (Fin.zero_le _),
        monotone_trimHi (r.2 s) ((intervals v i).monotone_lo s) ((intervals v i).monotone_hi s)
          (Fin.le_last _)⟩

variable (M) in
/-- **The trimming of the diagram of families of a cut model.** -/
def trimming : Local.Trimming M.diagram where
  pullbacks d := M.pullbacks fun i ↦ (d.unop i).len
  trim r v := trimFamily r v
  map_pull _ _ _ _ _ := rfl
  map_trim g _ r v := map_trimFamily g r v
  pull_trim _ _ _ := rfl
  trim_trim r r' v := trimFamily_trimFamily r r' v
  trim_one v := trimFamily_one v

end CutModel

end TangleGeneral.Excision
