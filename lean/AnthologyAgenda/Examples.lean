import AnthologyAgenda.Spec

namespace AnthologyAgenda.Examples

open Anthology AnthologyAgenda

def d (y m dd : Int) : Date := ⟨y, m, dd⟩

def mk (path offset : Nat) (prio : Priority) (sched due : Option Date) : Task :=
  ⟨⟨path, offset⟩, .open_, prio, sched, due, none, 0, false, 0⟩

def dec5 : Date := d 2026 12 5

def overMed : Task := mk 1 0 .med none (some (d 2026 12 3))
def overHighB : Task := mk 2 10 .high none (some (d 2026 12 3))
def overHighC : Task := mk 2 20 .high none (some (d 2026 12 3))
def rolled : Task := mk 1 10 .none_ (some (d 2026 12 2)) none
def schedToday : Task := mk 1 20 .none_ (some dec5) none
def schedTodayTie : Task := mk 2 30 .none_ (some dec5) none
def dueToday : Task := mk 1 30 .low none (some dec5)
def upHigh : Task := mk 1 40 .high (some (d 2026 12 8)) (some (d 2026 12 10))
def upDeferredPastDue : Task := mk 1 50 .med (some (d 2026 12 8)) (some (d 2026 12 7))
def inboxFlagged : Task := { mk 1 60 .none_ none none with invalid := 1 }
def inboxPlain : Task := mk 2 40 .none_ none none
def doneTask : Task := { mk 1 70 .none_ none (some (d 2026 12 1)) with status := .done }
def cancelledTask : Task := { mk 2 50 .none_ none none with status := .cancelled }
def weekly : Task := { mk 1 80 .none_ (some dec5) none with rule := some (.every ⟨1, .week⟩) }
def nearMax : Task :=
  { mk 2 60 .none_ (some (d 9999 12 30)) (some (d 9999 12 31)) with rule := some (.every ⟨1, .day⟩) }
def flaggedUp : Task := { upHigh with invalid := 1 }
def highToday : Task := mk 2 70 .high (some dec5) none
def schedEarlyDueLater : Task := mk 2 80 .none_ (some (d 2026 12 1)) (some dec5)
def dueTodaySchedLater : Task := mk 2 90 .none_ (some (d 2026 12 6)) (some dec5)
def dueTomorrowOnly : Task := mk 2 100 .none_ none (some (d 2026 12 6))
def schedLaterDueSoon : Task := mk 2 110 .none_ (some (d 2026 12 8)) (some (d 2026 12 6))
def pastMaxFlagged : Task :=
  { mk 2 120 .none_ (some (d 9999 12 31)) none with rule := some (.every ⟨1, .year⟩), pastMax := true }
def maxSched : Task := mk 2 130 .med (some (d 9999 12 31)) none
def twoInvalid : Task := { mk 2 140 .low (some (d 2026 12 4)) none with invalid := 2 }
def overFlagged : Task := { mk 2 150 .high none (some (d 2026 12 1)) with invalid := 1 }
def todayFlagged : Task := { mk 2 160 .none_ (some dec5) none with pastMax := true }
def bothCross : Task := { mk 2 170 .none_ (some (d 2026 12 6)) (some (d 2026 12 6)) with invalid := 1 }

def vault : List Task :=
  [overMed, overHighB, overHighC, rolled, schedToday, schedTodayTie, dueToday, upHigh,
    upDeferredPastDue, inboxFlagged, inboxPlain, doneTask, cancelledTask, weekly, nearMax,
    dueTodaySchedLater, dueTomorrowOnly, schedLaterDueSoon, pastMaxFlagged, maxSched, twoInvalid,
    overFlagged, todayFlagged, bothCross]

def rolledEdited : Task := { rolled with prio := .high }

def fileOneAfterEdit : List Task :=
  [overMed, rolledEdited, dueToday, upHigh, upDeferredPastDue, inboxFlagged, doneTask, weekly]

def weeklyDone : Task := { weekly with sched := some (d 2026 12 12) }
def dueTodayShifted : Task := { dueToday with loc := ⟨1, 31⟩ }

def scenario : List Op :=
  [.date (d 2026 12 3),
   .date (d 2026 12 9),
   .file 1 fileOneAfterEdit,
   .date dec5,
   .act weekly.loc .done,
   .date (d 2026 12 12),
   .act upHigh.loc .cancel,
   .resolve 1 .fail,
   .resolve 0 (.ok 1 [overMed, rolledEdited, dueTodayShifted, upHigh, upDeferredPastDue,
     inboxFlagged, doneTask, weeklyDone] ⟨30, 1, 2⟩),
   .act nearMax.loc .done,
   .act maxSched.loc .deferDay,
   .act twoInvalid.loc .removeInvalid,
   .act pastMaxFlagged.loc .removeRepeat,
   .act rolledEdited.loc (.defer (d 2026 12 20)),
   .act rolledEdited.loc .deferDay,
   .file 1 [overMed, dueTodayShifted],
   .resolve 4 .fail,
   .date (d 2026 11 30),
   .resolve 2 .fail,
   .resolve 3 (.ok 2 [overHighB, overHighC, schedTodayTie] ⟨140, 10, 10⟩),
   .date (d 2026 12 6)]

def rowA : Task := mk 3 0 .none_ (some dec5) none
def rowB : Task := mk 3 20 .none_ (some dec5) none
def inboxA : Task := mk 3 0 .none_ none none
def flaggedA : Task := { mk 3 0 .none_ (some dec5) none with invalid := 1 }
def sameSize (start : Nat) : Edit := ⟨start, 10, 10⟩
def insertSched : Edit := ⟨0, 10, 27⟩
def rowADone : Task := { rowA with status := .done }
def rowBDone : Task := { rowB with status := .done }
def inboxADeferred : Task := { inboxA with sched := some (d 2026 12 8) }
def rowBShifted : Task := { rowB with loc := ⟨3, 37⟩ }

def inboxAText : Task := { inboxA with text := 1 }
def rowBText : Task := { rowB with text := 2 }
def inboxATextDeferred : Task := { inboxAText with sched := some (d 2026 12 8) }
def rowBTextShifted : Task := { rowBText with loc := ⟨3, 37⟩ }
def otherTextAt37 : Task := { rowB with loc := ⟨3, 37⟩, text := 99 }
def deleteRowA : Edit := ⟨0, 20, 0⟩
def rowBAt0 : Task := { rowB with loc := ⟨3, 0⟩ }

end AnthologyAgenda.Examples
