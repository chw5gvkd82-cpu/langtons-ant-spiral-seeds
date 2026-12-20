import Spiral487x18487Data
import Corner.Main
namespace Spiral487x18487
open Ant Corner Corner.Bits Corner.Quarter
set_option maxHeartbeats 2000000
attribute [local irreducible] smallMask endMask guardMask initialMask seed lap firstData

-- Normalize initial pose to north at physical origin.
def tr (z : Cell) : Cell := (z.2 - (-8), -z.1 + (53))
def frame (p : Pose) : Pose := (tr p.1,(p.2.2,-p.2.1))
theorem inj : Function.Injective tr := by
  intro x y h
  simp only [tr, Prod.mk.injEq] at h
  ext <;> omega
theorem motion (p : Pose) (b : Bool) :
    advance (frame p) b = frame (advance p b) := by
  cases b <;> simp [advance,frame,tr,spin,Prod.ext_iff] <;> omega

def small : Finset Cell := (sites smallMask).toFinset.image (fun z => physical (tr z))
theorem card : small.card = 487 := by
  have i : Function.Injective (fun z => physical (tr z)) := fun _ _ h => inj (physical_inj h)
  exact (Finset.card_image_of_injective _ i).trans
    ((List.toFinset_card_of_nodup (sites_distinct _)).trans count)

def Fits (t : Nat) (p : Pose) (m : Nat) :=
  pose (run small t) = frame p ∧ ∀ z, colors (run small t) (tr z) = bit m z

theorem start : Fits 0 beginPose smallMask := by
  refine ⟨by rfl,?_⟩
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [colors, run, decide_eq_true_eq,small,Finset.mem_image,List.mem_toFinset]
  rw [← sites_spec]
  constructor
  · rintro ⟨q,h,e⟩
    exact inj (physical_inj e) ▸ h
  · exact fun h => ⟨z,h,rfl⟩

theorem drive_ok {n : Nat} {p q : Pose} {m b : Nat} (pass : White.drive n p m = some (q,b))
    {t : Nat} (fits : Fits t p m) : Fits (t+n) q b := by
  induction n generalizing t p m with
  | zero =>
    rw [White.drive,Option.some.injEq,Prod.mk.injEq] at pass
    obtain ⟨rfl,rfl⟩ := pass
    exact fits
  | succ n ih =>
    rw [White.drive] at pass
    split at pass
    · rename_i h
      have first : colors (run small t) (pose (run small t)).1 = bit m p.1 := by
        rw [fits.1]
        exact fits.2 _
      obtain ⟨_,hp,hc⟩ := one_step _ first
      rw [Nat.add_succ,← Nat.succ_add]
      refine ih pass (t:=t+1) ?_
      constructor
      · rw [run,hp,fits.1,motion]
      · intro z
        rw [run,hc,fits.1,toggle_bit _ h]
        have eq : (frame p).1 = tr z ↔ p.1 = z := inj.eq_iff
        simp only [Corner.flip,eq,fits.2]
    · contradiction

theorem joined : Fits 18487 origin endMask := drive_ok replay start

theorem miss (k : Nat) (z : Cell) (h : bit guardMask z = true) : T k z = [] := by
  induction k generalizing z with
  | zero =>
    rw [T,reconstructed,show entry nw 0 = origin from rfl]
    apply Classical.byContradiction
    intro ne
    have g := checked clear z ne
    rw [h] at g
    contradiction
  | succ k ih =>
    rw [comparison]
    exact ih _ (List.all_eq_true.mp closed z ((sites_spec _ _).mpr h))

theorem readHere (p : Pose) (u : Word) (j : Nat) (hj : j < u.length) :
    history (stop p (u.take j)).1 p u ≠ [] := by
  induction u generalizing p j with
  | nil => simp at hj
  | cons b u ih =>
    cases j with
    | zero => simp [history,stop]
    | succ j =>
      simp only [List.take_succ_cons,stop,history]
      split
      · exact List.cons_ne_nil _ _
      · exact ih _ j (Nat.lt_of_succ_lt_succ hj)

theorem safe (t : Nat) : bit guardMask (pose (run seed t)).1 ≠ true := by
  obtain ⟨k,j,rfl,h⟩ := covers t
  rw [(walk k j h).1]
  intro m
  exact readHere _ _ _ h (miss k _ m)

def Agree (t : Nat) : Prop :=
  pose (run small (18487+t)) = frame (pose (run seed t)) ∧
  ∀ z, bit guardMask z ≠ true →
    colors (run small (18487+t)) (tr z) = colors (run seed t) z

theorem merge : Agree 0 := by
  refine ⟨joined.1,?_⟩
  intro z hz
  rw [joined.2,input_color]
  apply Bool.eq_iff_iff.mpr
  have e := bit_union endMask guardMask z
  rw [united,bit_union] at e
  exact ⟨fun h => (e.mpr (Or.inl h)).resolve_right hz,
    fun h => (e.mp (Or.inl h)).resolve_right hz⟩

theorem next (t : Nat) (h : Agree t) :
    turn (run small (18487+t)) = turn (run seed t) ∧ Agree (t+1) := by
  have here : colors (run small (18487+t)) (pose (run small (18487+t))).1 =
      colors (run seed t) (pose (run seed t)).1 := by
    rw [h.1]
    exact h.2 _ (safe t)
  obtain ⟨a,b,c⟩ := one_step _ here
  obtain ⟨d,e,g⟩ := one_step (run seed t) (b:=colors (run seed t) (pose (run seed t)).1) rfl
  refine ⟨a.trans d.symm,?_,?_⟩
  · rw [Nat.add_succ,run,run,e,b,h.1,motion]
  · intro z hz
    rw [Nat.add_succ,run,run,c,g,h.1]
    have eq : (frame (pose (run seed t))).1 = tr z ↔ (pose (run seed t)).1 = z := inj.eq_iff
    simp only [Corner.flip,eq,h.2 z hz]

theorem sync (t : Nat) : Agree t := by
  induction t with
  | zero => exact merge
  | succ t ih => exact (next t ih).2
theorem turns (t : Nat) : turn (run small (18487+t)) = turn (run seed t) :=
  (next t (sync t)).1

theorem nonperiodic (T P : Nat) (p : 0 < P) :
    ∃ t ≥ T, turn (run small t) ≠ turn (run small (t+P)) := by
  obtain ⟨t,ht,ne⟩ := Ant.theorem1.2.2.2 T P p
  refine ⟨18487+t,by omega,?_⟩
  rw [Nat.add_assoc,turns,turns]
  exact ne

theorem counterexample487 : ∃ B : Finset Cell, B.card = 487 ∧
    ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run B (T+j))) := by
  refine ⟨small,card,?_⟩
  rintro ⟨T,r,_,h⟩
  obtain ⟨j,ne⟩ := fails_of_mismatch (B₀:=small) (fun t => nonperiodic t 104 (by decide)) T r
  exact ne (h j)

#print axioms sync
#print axioms nonperiodic
#print axioms counterexample487
end Spiral487x18487

