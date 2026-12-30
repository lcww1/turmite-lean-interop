"""Restore the proof labels used by pre-Short19 roster selectors."""


def before_control(rows):
    for row in rows:
        if row['rule']=='LLRRRRLRRLRLRLRR':
            row['blank_status'] = 'conditional on entrance'
        if row['study'] in ('Short 19','Rigid 19'):
            row['blank_status'] = 'survey only'
