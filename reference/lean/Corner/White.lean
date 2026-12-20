import Corner.WhiteRays

/-!
The all-white start has the precise 104-turn tail of Challenge. This
checks the background statement on page 1 separately from the disproof.
No minimal time of onset is asserted.
-/
namespace Corner.White
open Ant Bits

def displacement (k : Nat) : Cell := travel k origin.1
def time (k : Nat) := 10000+104*k
def atTime (k : Nat) := run ∅ (time k)
def Ready (k : Nat) :=
  pose (atTime k) = slide (displacement k) gate ∧
  ∀ z, Need z → colors (atTime k) (plus (displacement k) z) = bit before z

noncomputable def finish (k : Nat) : Board := by
  classical
  exact fun q =>
    let z := minus (displacement k) q
    if Need z then bit after z else colors (atTime k) q

/-- All queries on a shifted block have the same colors. Untouched
cells outside the forward rays retain their own colors. -/
theorem step_block (k : Nat) (h : Ready k) :
    Follows ∅ (time k) (slide (displacement k) gate) block (finish k) := by
  classical
  apply execute h.1
  intro q
  rw [history_slide]
  let z := minus (displacement k) q
  by_cases hz : Need z
  · have a := h.2 z hz
    have m : plus (displacement k) z = q := by simp [z,plus,minus]
    rw [m] at a
    have b : finish k q = bit after z := if_pos hz
    rw [b,show colors (run ∅ (time k)) q = bit before z from a]
    exact (simulate_sound one.2.2.2).2 _
  · have miss : history z gate block = [] :=
      Classical.byContradiction fun e => hz (current _ e)
    have b : finish k q = colors (atTime k) q := if_neg hz
    rw [show history (minus (displacement k) q) gate block = [] from miss,b]
    rfl

/-- The same block always begins in the required translated state. -/
theorem ready (k : Nat) : Ready k := by
  induction k with
  | zero =>
    have e : displacement 0 = origin.1 := by simp [displacement,travel]
    rw [Ready,e]
    exact ⟨setup.1,fun z _ => setup.2 z⟩
  | succ k ih =>
    have steps := step_block k ih
    have ht : time (k+1) = time k + block.length := by
      rw [one.1,time,time]; omega
    constructor
    · rw [atTime,ht,steps.finish,stop_slide,one.2.2.1]
      simp only [slide,plus,gate,delta,displacement,travel,Prod.mk.injEq,eq_self_iff_true,and_true]
      constructor <;> omega
    · intro z need
      have e : minus (displacement k) (plus (displacement (k+1)) z) = plus delta z := by
        simp only [minus,displacement,travel,plus,delta,Prod.mk.injEq]
        constructor <;> omega
      rw [atTime,ht,steps.board]
      have g : Need (minus (displacement k) (plus (displacement (k+1)) z)) := by
        rw [e]; exact later z need
      have final : finish k (plus (displacement (k+1)) z) =
          bit after (minus (displacement k) (plus (displacement (k+1)) z)) := by
        classical
        exact if_pos g
      rw [final,e,colors_agree z need]

/-- A pre-turn position on any repeated block is the corresponding
prefix endpoint of the same path translated by (−2k,−2k). -/
theorem aligned (k j : Nat) (hj : j < 104) :
    pose (run ∅ (time k+j)) = slide (displacement k) (stop gate (block.take j)) ∧
    w[j]? = some (turn (run ∅ (time k+j))) := by
  have m := (step_block k (ready k)).visits j (by rw [one.1]; exact hj)
  rwa [stop_slide,one.2.1] at m

end Corner.White

namespace Ant
open Corner Corner.White

private theorem white_shift (s t : State) (k : Nat) (p : Pose)
    (x : pose s = slide (displacement k) p)
    (y : pose t = slide (displacement (k+1)) p) :
    t.pos = (s.pos.1-2,s.pos.2-2) ∧ t.heading = s.heading := by
  have inj : ∀ a b : Fin 4, e a = e b → a = b := by decide +kernel
  simp only [pose,paper,slide,displacement,travel,plus,Prod.mk.injEq] at x y
  exact ⟨Prod.ext (by omega) (by omega),inj _ _ (y.2.trans x.2.symm)⟩

/-- The all-white ant, facing north at the origin. From step 10000 on
the printed 104-turn highway word repeats forever. Corresponding poses
are separated by (−2,−2), with no change of heading. -/
theorem blank_highway (j : Nat) :
    w[j%104]? = some (turn (run ∅ (10000+j))) ∧
    (run ∅ (10000+j+104)).pos =
      ((run ∅ (10000+j)).pos.1-2,(run ∅ (10000+j)).pos.2-2) ∧
    (run ∅ (10000+j+104)).heading = (run ∅ (10000+j)).heading := by
  let k := j / 104
  have h : j%104 < 104 := Nat.mod_lt _ (by decide)
  obtain ⟨x,g⟩ := aligned k _ h
  have y := (aligned (k+1) _ h).1
  have t : time k+j%104 = 10000+j := by unfold time k; omega
  have u : time (k+1)+j%104 = 10000+j+104 := by unfold time k; omega
  rw [t] at x g
  rw [u] at y
  exact ⟨g,white_shift _ _ k _ x y⟩

#print axioms Corner.White.step_block
#print axioms Corner.White.ready
#print axioms Corner.White.aligned
#print axioms blank_highway
end Ant
