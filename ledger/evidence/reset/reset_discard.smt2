(set-logic QF_BV)
; benchmark generated from python API
(set-info :status unknown)
(assert
 (let (($x277 (or (and true (and (distinct (_ bv1 64) (_ bv1 64)) true)))))
(let (($x236 (not (or true))))
(or $x236 $x277))))
(check-sat)
